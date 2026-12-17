module
public import Proofs.NumberField.NumberFieldPlaceDerivation
public import Proofs.General.AuxLeLemmas21
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEqZero3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationLe12
public import Proofs.MvPolynomial.MvpolyAlgHomCard4
public import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq13
public import Proofs.MvPolynomial.MvpolyPolyMatrix130

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_340.AuxNs1808
open aux_sym_4157 NumberField MvPolynomial Module aux_sym_5167.V.aux_sym_7037
open Fintype (card)

theorem aeval_eq_of_mvpoly_ring_hom_lem_33 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (y : τ → K)
    (H : MvPolynomial τ ℤ) : aeval (fun i => f (y i)) H = f (aeval y H) := by
  rw [map_aeval, RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ L)]
  rfl

theorem aux_lem_27106 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) {y : τ → K} {x : K} {g : ℕ}
    (h : aux_sym_9536 g y x) : aux_sym_9536 g (fun i => f (y i)) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o
    cases o <;> rfl
  rw [this, aeval_eq_of_mvpoly_ring_hom_lem_33, he, map_zero]

theorem aux_lem_3958 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    {y : τ → K} {x : K} {g : ℕ} (h : aux_sym_9536 g (fun i => f (y i)) (f x)) : aux_sym_9536 g y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o
    cases o <;> rfl
  rw [this, aeval_eq_of_mvpoly_ring_hom_lem_33] at he
  rw [he, map_zero]

theorem aux_lem_28991 {ρ τ K : Type} [CommRing K] {y' : ρ → K} {y : τ → K} (e : ρ → τ)
    (he : Function.Injective e) (hy : ∀ j, y (e j) = y' j) {x : K} {g : ℕ} (h : aux_sym_9536 g y' x) :
    aux_sym_9536 g y x := by
  obtain ⟨H, hH, hb, aux_sym_398⟩ := h
  refine ⟨rename (Option.map e) H, ?_, ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ (Option.map_injective he) (h0.trans (map_zero _).symm))
  · exact aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs6893.aux_sym_10023 (Option.map_injective he) hb
  · have hc : ((fun o : Option τ => o.elim x y) ∘ Option.map e) = fun o => o.elim x y' := by
      funext o
      cases o
      · rfl
      · exact hy _
    rw [aeval_rename, hc]
    exact aux_sym_398

theorem aux_lem_13324 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : aux_sym_9536 2 y (y i) := by
  refine ⟨X none + -X (some i), fun h => ?_, AuxNs3435.aux_lem_33424 (AuxNs3435.mvpoly_lem_226 _)
    (AuxNs3435.aux_lem_16499 (AuxNs3435.mvpoly_lem_226 _)), by simp⟩
  have := congrArg (MvPolynomial.eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
  simp at this

theorem aux_lem_12297 {τ K : Type} [CommRing K] (y : τ → K) : aux_sym_9536 2 y 1 := by
  refine ⟨X none + C (-1), fun h => ?_, AuxNs3435.aux_lem_33424 (AuxNs3435.mvpoly_lem_226 _)
    (AuxNs3435.mvpoly_lem_66 (by norm_num)), by simp⟩
  have := congrArg (MvPolynomial.eval fun _ : Option τ => (0 : ℤ)) h
  simp at this

theorem aux_ne_zero_lem_170 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : aux_sym_7846 d u ≠ 0) (i : ι) : u i ≠ 0 := by
  intro h0
  apply h
  unfold aux_sym_7846
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]

theorem sum_eq_of_card_lem_2 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (h_step_32240 : AuxNs32.AuxNs2804 G) (hR : AuxNs32.aux_sym_309 G) (E : AuxNs1828)
    (g : ℕ) {μ ι : Type} [Fintype ι] (A : μ → ι → E.K) (b : μ → E.K) (hι : card ι ≤ g)
    (hA : ∀ m j, aux_sym_9536 g E.y (A m j)) (hb : ∀ m, aux_sym_9536 g E.y (b m))
    (h_step_2799 : ∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) :
    ∃ c : ι → E.K, (∀ j, aux_sym_9536 (G (G (G g))) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m := by
  classical
  obtain ⟨c', hc'⟩ := h_step_2799
  obtain ⟨r, f, e, aux_sym_6395, h_step_26873⟩ := AuxNs32.AuxNs1834.det_ne_zero_lem_26 A
  set M : Matrix (Fin r) (Fin r) E.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' h_step_3248
    by_contra aux_sym_8036
    exact aux_sym_6395 (Matrix.det_zero_of_column_eq aux_sym_8036 fun i => by simp [M, h_step_3248])
  let c0 : Fin r → E.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → E.K := Function.extend e c0 0
  have hsum : ∀ v : ι → E.K, ∑ j, v j * c j = ∑ k, v (e k) * c0 k := by
    intro v
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have aux_sym_10077 : ∀ k, ∑ j, A (f k) j * c j = b (f k) := by
    intro k
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ aux_sym_6395]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have hcard : Fintype.card (Fin r) ≤ g := (Fintype.card_le_of_injective e he).trans hι
      have h_step_44843 : ∀ k₁ k₂, aux_sym_9536 g E.y (M k₁ k₂) := fun k₁ k₂ => hA (f k₁) (e k₂)
      have hentry : ∀ k₁ k₂, aux_sym_9536 g E.y (M.updateCol k (b ∘ f) k₁ k₂) := by
        intro k₁ k₂
        rw [Matrix.updateCol_apply]
        split_ifs
        · exact hb (f k₁)
        · exact h_step_44843 k₁ k₂
      have aux_sym_1515 : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [aux_sym_1515]
      have hd := (hR E g (Fin r)).2 M hcard h_step_44843
      have hn := (hR E g (Fin r)).2 _ hcard hentry
      have hinv := (h_step_32240 E (G g) _ _ hd hd).2.2.2.1
      have hn' := AuxNs32.AuxNs1834.aux_sym_10705 (AuxNs32.AuxNs1834.aux_le_lem_22 hG (G g)) hn
      exact (h_step_32240 E (G (G g)) _ _ hinv hn').2.1
    · have hc : c j = 0 := by
        simp [c, Function.extend_apply' _ _ _ hj]
      rw [hc]
      exact AuxNs32.AuxNs1834.aux_lem_19447 _ (by have := hG.aux_le_lem_2123 (G (G g)); omega)
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun E.K).mp (h_step_26873 m)
    have aux_sym_8385 : ∀ v : ι → E.K, ∑ j, A m j * v j = ∑ k, l k * ∑ j, A (f k) j * v j := by
      intro v
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [aux_sym_8385, ← hc', aux_sym_8385]
    simp only [aux_sym_10077, hc']

theorem of_card_lem_27 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hD : AuxNs32.auxDef_230 G) {K τ ρ : Type} [Field K] [CharZero K]
    [Fintype τ] [Fintype ρ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {y' : ρ → K}
    (hy' : AlgebraicIndependent ℚ y') {g : ℕ} (hcard : card τ + card ρ + 1 ≤ g)
    (hsize : ∀ j, aux_sym_9536 g y (y' j)) {f : K} (hf : aux_sym_9536 (G g) y' f) : aux_sym_9536 (G (G g)) y f := by
  classical
  set t : Set K := Set.range y' ∪ Set.range y with ht
  have h_step_25435 : ∀ v ∈ t, aux_sym_9536 g y v := by
    rintro v (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact hsize j
    · exact AuxNs32.AuxNs1824.aux_sym_10705 (by have := Fintype.card_pos_iff.mpr ⟨i⟩; omega) (aux_lem_13324 y i)
  obtain ⟨u, aux_sym_10045, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (Set.range y') t Set.subset_union_left
    hy'.to_subtype_range
  have hut : u ⊆ t := hu.prop.2
  have hind : AlgebraicIndependent ℚ ((↑) : u → K) := hu.prop.1
  have hfin : u.Finite := ((Set.finite_range y').union (Set.finite_range y)).subset hut
  let _ : Fintype u := hfin.fintype
  have halg : ∀ v ∈ t, IsAlgebraic (Algebra.adjoin ℚ (Set.range ((↑) : u → K))) v := by
    intro v aux_sym_6589
    rw [Subtype.range_coe]
    by_contra h
    have hvu : v ∉ u := fun hvu => h (isAlgebraic_algebraMap
      (⟨v, Algebra.subset_adjoin hvu⟩ : Algebra.adjoin ℚ u))
    have h_step_35346 : AlgebraicIndepOn ℚ id (insert v u) := AlgebraicIndepOn.insert hu.prop.1 (by rw [Set.image_id]; exact h)
    exact hvu (hu.2 ⟨h_step_35346, Set.insert_subset aux_sym_6589 hut⟩ (Set.subset_insert v u) (Set.mem_insert v u))
  have hcu : card u ≤ card τ := AuxNs32.AuxNs1824.card_le_lem_284 hy hind fun v =>
    AuxNs32.AuxNs1824.aux_sym_6781 hy (h_step_25435 v (hut v.2))
  let aux_sym_9597 : AuxNs1828 := { K := K, τ := τ, y := y, indep := hy }
  let aux_sym_8670 : AuxNs1828 := { K := K, τ := u, y := ((↑) : u → K), indep := hind }
  have h_step_241 : ∀ i, aux_sym_9536 (G g) ((↑) : u → K) (y i) := by
    intro i
    refine hD aux_sym_9597 g (Option u) (fun o => o.elim (y i) (↑)) ⟨show card τ ≤ g by omega,
      by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
    · rintro (_ | v)
      · exact h_step_25435 _ (Set.mem_union_right _ ⟨i, rfl⟩)
      · exact h_step_25435 _ (hut v.2)
    · exact (hind.option_iff_transcendental (y i)).mp hi (halg _ (Set.mem_union_right _ ⟨i, rfl⟩))
  have hfu : aux_sym_9536 (G g) ((↑) : u → K) f :=
    aux_lem_28991 (y' := y') (y := ((↑) : u → K)) (fun j => ⟨y' j, aux_sym_10045 ⟨j, rfl⟩⟩)
          (fun j j' h => hy'.injective (congrArg Subtype.val h))
      (fun _ => rfl) hf
  have h_step_47354 : g ≤ G g := by have := hG.aux_le_lem_2123 g; omega
  refine hD aux_sym_8670 (G g) (Option τ) (fun o => o.elim f y) ⟨show card u ≤ G g by omega,
    by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
  · rintro (_ | i)
    · exact hfu
    · exact h_step_241 i
  · have hle := AuxNs32.AuxNs1824.card_le_lem_284 hind hi fun o => by
      cases o with
      | none => exact AuxNs32.AuxNs1824.aux_sym_6781 hind hfu
      | some i => exact AuxNs32.AuxNs1824.aux_sym_6781 hind (h_step_241 i)
    rw [Fintype.card_option] at hle
    change card τ + 1 ≤ card u at hle
    omega

end aux_sym_5167.V.AuxNs1934.aux_sym_340.AuxNs1808

namespace aux_sym_5167.V.AuxNs1934.aux_sym_340
open aux_sym_4157 NumberField Module MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479.aux_sym_340 AuxNs1808
open aux_sym_5167.V.aux_sym_6479.aux_sym_340.AuxNs3406 (sum_eq_of_derivation_lem_19 lin_indep_lem_37 aux_lem_477 aux_lem_21500
  aux_sym_9060 eq_of_ring_hom_lem_305)
open Fintype (card)

theorem aux_lem_7211 : AuxNs3406 := by
  intro dual ext compare G G' hL h_step_53332 hquot hcon X g K₁ _ _ _ 𝒯 K₀ μ _ _ _ ι x n aux_sym_1508 B _ u hX aux_sym_3171 hgen hcard
    hxs hus hjs
  classical
  obtain ⟨h_step_32240, hR, h_step_29959, -, h_step_20468, -, -, h_step_10585, -, -, -, -⟩ := h_step_53332
  have hG : aux_sym_8606 G := hL.1
  have h_step_22516 : ∀ b, b ≤ G b := fun b => by have := hG.aux_le_lem_2123 b; omega
  have h4 : ∀ b, 4 * b + 2 ≤ G b := fun b => by
    have h1 := hG.2 b
    have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have h_step_36575 : ∀ {v : ℕ} (i : ℕ), v ≤ G^[i] g → i ≤ 99 → v ≤ G' g := fun i aux_sym_6589 hi => hL.le aux_sym_6589 hi
  have hXs : AuxNs302 g X.toAuxStruct16 X.y X.c X.w := hX
  have h_step_13823 := hXs.card_le
  set aux_sym_3415 : Fin X.m ⊕ Fin X.s → K₁ := algebraMap X.K K₁ ∘ X.y with h_step_33655
  have h_step_19717 : AlgebraicIndependent ℚ aux_sym_3415 :=
    hXs.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K K₁) (algebraMap X.K K₁).injective
  let aux_sym_9697 : AuxNs1828 := { K := K₁, τ := Fin X.m ⊕ Fin X.s, y := aux_sym_3415, indep := h_step_19717 }
  have hcs : ∀ k, aux_sym_9536 g aux_sym_3415 (algebraMap X.K K₁ (X.c k)) := fun k =>
    aux_lem_27106 (algebraMap X.K K₁) (hXs.size.1 k)
  let M : IntermediateField ℚ K₁ := IntermediateField.adjoin ℚ
    (Set.range (fun k => algebraMap X.K K₁ (X.c k)) ∪ Set.range fun l => ι (x l))
  let aux_sym_2906 : X.γ → M := fun k => ⟨algebraMap X.K K₁ (X.c k), IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨k, rfl⟩)⟩
  let h_step_25286 : μ → M := fun l => ⟨ι (x l), IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨l, rfl⟩)⟩
  have h_step_50973 : IntermediateField.adjoin ℚ (Set.range (Sum.elim aux_sym_2906 h_step_25286)) = ⊤ := by
    have aux_sym_5060 : (IntermediateField.adjoin ℚ (Set.range (Sum.elim aux_sym_2906 h_step_25286))).map M.val = M := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp, Sum.comp_elim, Set.Sum.elim_range]
      rfl
    rw [eq_top_iff]
    intro v _
    have aux_sym_6589 : (v : K₁) ∈ (IntermediateField.adjoin ℚ (Set.range (Sum.elim aux_sym_2906 h_step_25286))).map M.val := by
      rw [aux_sym_5060]
      exact v.2
    obtain ⟨w, hw, hwv⟩ := (IntermediateField.mem_map _).mp aux_sym_6589
    rwa [show w = v from Subtype.ext hwv] at hw
  let h_step_19545 : IntermediateField ℚ M := IntermediateField.adjoin ℚ (Set.range aux_sym_2906)
  have h_step_28083 : IntermediateField.adjoin h_step_19545 (Set.range h_step_25286) = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := ℚ), IntermediateField.adjoin_adjoin_left,
      ← Set.Sum.elim_range, h_step_50973]
  have : Algebra.IsAlgebraic (Algebra.adjoin h_step_19545 (Set.range h_step_25286)) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, h_step_28083, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨aux_sym_569, htS, h_step_23559⟩ := exists_isTranscendenceBasis_subset (R := h_step_19545) (Set.range h_step_25286)
  have : Finite aux_sym_569 := ((Set.finite_range h_step_25286).subset htS).to_subtype
  let n' := Nat.card aux_sym_569
  let aux_sym_5370 : Fin n' ≃ aux_sym_569 := (Finite.equivFin aux_sym_569).symm
  have hpre : ∀ k, ∃ l, h_step_25286 l = (aux_sym_5370 k : M) := fun k => htS (aux_sym_5370 k).2
  choose t aux_sym_3163 using hpre
  let YT : Fin n' → M := fun k => h_step_25286 (t k)
  have h_step_27748 : IsTranscendenceBasis h_step_19545 YT := by
    have h := h_step_23559.comp_equiv aux_sym_5370
    convert h using 1
    funext k
    exact aux_sym_3163 k
  have h_step_961 : n' ≤ card μ := by
    have hinj : Function.Injective t := fun a b h => h_step_27748.1.injective (by simp only [YT, h])
    simpa using Fintype.card_le_of_injective t hinj
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (Sum.elim aux_sym_2906 h_step_25286))) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, h_step_50973, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨aux_sym_4655, htY, h_step_5450⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range (Sum.elim aux_sym_2906 h_step_25286))
  have h_step_54932 : aux_sym_4655.Finite := (Set.finite_range _).subset htY
  let _ : Fintype aux_sym_4655 := h_step_54932.fintype
  have h_step_17277 : card aux_sym_4655 ≤ card X.γ + card μ := by
    have h_step_38705 : ∀ v : aux_sym_4655, ∃ q, Sum.elim aux_sym_2906 h_step_25286 q = v := fun v => htY v.2
    choose σ hσ using h_step_38705
    have hinj : Function.Injective σ := fun a b h => Subtype.ext ((hσ a).symm.trans ((congrArg _ h).trans (hσ b)))
    simpa using Fintype.card_le_of_injective σ hinj
  have h_step_12508 : ∀ v ∈ Set.range (Sum.elim aux_sym_2906 h_step_25286), aux_sym_9536 g aux_sym_3415 (v : K₁) := by
    rintro _ ⟨(k | l), rfl⟩
    · exact hcs k
    · exact hxs l
  let h_step_6793 : aux_sym_4655 → K₁ := fun v => ((v : M) : K₁)
  have h_step_9890 : AlgebraicIndependent ℚ h_step_6793 := h_step_5450.1.map' (f := M.val) Subtype.val_injective
  have hA1 := h_step_22516 g
  have hA2 := h_step_22516 (G g)
  have hB1 := h4 g
  have aux_sym_4104 := h4 (G g)
  have h_step_40842 : ∀ v : M, aux_sym_9536 (G g) aux_sym_3415 (v : K₁) → aux_sym_9536 (G (G g)) ((↑) : aux_sym_4655 → M) v := by
    intro v aux_sym_6589
    refine aux_lem_3958 (algebraMap M K₁) (algebraMap M K₁).injective ?_
    refine h_step_29959 aux_sym_9697 (G g) (Option aux_sym_4655) (fun o => o.elim (v : K₁) h_step_6793)
      ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
    · rintro (_ | w)
      · exact aux_sym_6589
      · exact AuxNs32.AuxNs1824.aux_sym_10705 hA1 (h_step_12508 _ (htY w.2))
    · have h' : AlgebraicIndependent ℚ (fun o : Option aux_sym_4655 => o.elim v (↑)) :=
        AlgebraicIndependent.of_comp M.val (by convert hi using 1; funext o; cases o <;> rfl)
      have := h_step_5450.isAlgebraic
      exact (h_step_5450.1.option_iff_transcendental v).mp h' (Algebra.IsAlgebraic.isAlgebraic v)
  obtain ⟨aux_sym_10601, h_step_27127, h_step_49554⟩ := dual M h_step_19545 n' YT h_step_27748
  let Y : AuxStruct16 :=
    { K := M, κ := h_step_19545, fld_2344 := IntermediateField.fg_adjoin_of_finite (Set.finite_range aux_sym_2906)
      fg := ⟨Finset.univ.image h_step_25286, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact h_step_28083⟩
      s := n', T := YT, basis := h_step_27748, D := aux_sym_10601, vertical := h_step_27127, dual := h_step_49554 }
  have h_step_22883 : AuxNs302 (G (G g)) Y ((↑) : aux_sym_4655 → M) aux_sym_2906 h_step_25286 :=
    { indep := h_step_5450.1
      base := rfl
      top := h_step_50973
      card_le := by show card aux_sym_4655 + card X.γ + card μ + n' ≤ G (G g); omega
      size := ⟨fun k => h_step_40842 _ (AuxNs32.AuxNs1824.aux_sym_10705 hA1 (hcs k)),
        fun l => h_step_40842 _ (AuxNs32.AuxNs1824.aux_sym_10705 hA1 (hxs l)),
        fun k => h_step_40842 _ (AuxNs32.AuxNs1824.aux_sym_10705 hA1 (hxs (t k)))⟩ }
  have h_step_54900 : ∀ p : K₀, ι p ∈ M := by
    have hle : IntermediateField.adjoin ℚ (Set.range x) ≤ M.comap ι.toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨l, rfl⟩)
    intro p
    have hp : p ∈ IntermediateField.adjoin ℚ (Set.range x) := by
      rw [show IntermediateField.adjoin ℚ (Set.range x) = ⊤ from hgen]
      exact IntermediateField.mem_top
    exact hle hp
  obtain ⟨ι', hι'⟩ := aux_lem_477 (algebraMap M K₁) ι fun p => ⟨⟨ι p, h_step_54900 p⟩, rfl⟩
  have hfg : (⊤ : IntermediateField ℚ K₀).FG :=
    ⟨Finset.univ.image x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hgen⟩
  have hT : Y.T = ι' ∘ (x ∘ t) := funext fun k => Subtype.ext (hι' (x (t k))).symm
  have h_step_45074 : ∀ a i, aux_sym_9536 (G (G g)) ((↑) : aux_sym_4655 → M) (ι' (u a i)) := fun a i =>
    h_step_40842 _ (by rw [show ((ι' (u a i) : M) : K₁) = ι (u a i) from hι' _]
                       exact AuxNs32.AuxNs1824.aux_sym_10705 hA1 (hus a i))
  have h_step_36960 : ∀ a, aux_sym_7846 aux_sym_1508 (u a) ≠ 0 ∧ aux_sym_9536 (G (G g)) ((↑) : aux_sym_4655 → M) (ι' (aux_sym_7846 aux_sym_1508 (u a))) := fun a =>
    ⟨(hjs a).1, h_step_40842 _ (by rw [show ((ι' (aux_sym_7846 aux_sym_1508 (u a)) : M) : K₁) = ι (aux_sym_7846 aux_sym_1508 (u a)) from hι' _]
                                   exact AuxNs32.AuxNs1824.aux_sym_10705 hA1 (hjs a).2)⟩
  obtain ⟨ψ, S, 𝒢, h𝒢, h_step_8165, h_step_32760, hC⟩ := hcon (G (G g)) Y aux_sym_4655 X.γ μ ((↑) : aux_sym_4655 → M) aux_sym_2906 h_step_25286 h_step_22883 K₀ hfg ι' n aux_sym_1508
    (x ∘ t) hT B u (by omega) h_step_45074 h_step_36960
  have aux_sym_5044 := h_step_22516 (G (G g))
  have aux_sym_9466 := h_step_22516 (G (G (G g)))
  have aux_sym_1810 := h_step_22516 (G (G (G (G g))))
  have h_step_36256 : ∀ f ∈ 𝒢, aux_sym_9536 (G (G (G (G g)))) aux_sym_3415 (f : K₁) := by
    intro f hf
    have h1 : aux_sym_9536 (G (G (G g))) h_step_6793 (f : K₁) := aux_lem_27106 (algebraMap M K₁) (h𝒢.2 f hf)
    exact of_card_lem_27 hG h_step_29959 h_step_19717 h_step_9890 (g := G (G g)) (by omega)
      (fun v => AuxNs32.AuxNs1824.aux_sym_10705 (by omega) (h_step_12508 _ (htY v.2))) h1
  have h_step_31595 : h_step_19545.map M.val = 𝒯.κ.map (algebraMap X.K K₁).toRatAlgHom := by
    rw [aux_sym_3171.1, hXs.base]
    simp only [h_step_19545, IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have h_step_25100 : ∀ c ∈ h_step_19545, ∃ c₀ ∈ 𝒯.κ, algebraMap X.K K₁ c₀ = (c : K₁) := by
    intro c hc
    have h : (c : K₁) ∈ h_step_19545.map M.val := (IntermediateField.mem_map _).mpr ⟨c, hc, rfl⟩
    rw [h_step_31595] at h
    exact (IntermediateField.mem_map _).mp h
  have h_step_27626 : ∀ a, ∀ c ∈ h_step_19545, 𝒯.D a (algebraMap M K₁ c) = 0 := fun a c hc => by
    obtain ⟨c₀, hc₀, h⟩ := h_step_25100 c hc
    rw [show algebraMap M K₁ c = (c : K₁) from rfl, ← h]
    exact 𝒯.vertical a c₀ hc₀
  have hchain : ∀ a (v : M), 𝒯.D a (algebraMap M K₁ v) =
      ∑ l, 𝒯.D a (algebraMap M K₁ (YT l)) * algebraMap M K₁ (aux_sym_10601 l v) :=
    fun a v => sum_eq_of_derivation_lem_19 ext (algebraMap M K₁) h_step_19545 YT h_step_27748 aux_sym_10601 h_step_27127 h_step_49554 (𝒯.D a) (h_step_27626 a) v
  have hrows : LinearIndependent K₁ (fun k a => 𝒯.D a (ι (x (t k)))) := by
    have hind := aux_lem_21500 (algebraMap M K₁) h_step_19545 (𝒯.κ.map (algebraMap X.K K₁).toRatAlgHom)
      (fun c hc => by
        obtain ⟨c₀, hc₀, h⟩ := h_step_25100 c hc
        exact (IntermediateField.mem_map _).mpr ⟨c₀, hc₀, h⟩)
      (fun c hc => by
        rw [← h_step_31595] at hc
        exact (IntermediateField.mem_map _).mp hc) h_step_27748.1
    have h_step_55675 : (⇑(algebraMap M K₁) ∘ YT) = fun k => ι (x (t k)) := funext fun k => rfl
    rw [h_step_55675] at hind
    exact lin_indep_lem_37 ext 𝒯 _ hind
  let B' := {p : B × (Fin n' → Fin n) // aux_sym_7846 aux_sym_10601 (ι' ∘ u p.1 ∘ p.2) ≠ 0}
  let u'' : B' → Fin n' → K₁ := fun p k => ι (u p.1.1 (p.1.2 k))
  let aux_sym_998 : B' → Matrix (Fin n') (Fin n') K₁ := fun p => Matrix.of fun l k =>
    algebraMap M K₁ (aux_sym_10601 l (ι' (u p.1.1 (p.1.2 k))) / ι' (u p.1.1 (p.1.2 k)))
  have aux_sym_6395 : ∀ p : B', (aux_sym_998 p).det = algebraMap M K₁ (aux_sym_7846 aux_sym_10601 (ι' ∘ u p.1.1 ∘ p.1.2)) := fun p => by
    rw [aux_sym_7846, RingHom.map_det]
    rfl
  have h_step_51146 : ∀ (p : B') k a, 𝒯.D a (u'' p k) / u'' p k = ∑ l, 𝒯.D a (ι (x (t l))) * aux_sym_998 p l k := by
    intro p k a
    have hu : u'' p k = algebraMap M K₁ (ι' (u p.1.1 (p.1.2 k))) := (hι' _).symm
    rw [hu, hchain a, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [aux_sym_998, Matrix.of_apply, map_div₀, mul_div_assoc]
    rfl
  have h_step_12033 : ∀ a, aux_sym_9697.AuxStruct302 (G g) (fun i => 𝒯.D a (aux_sym_9697.y i)) := by
    intro a
    refine ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, ?_⟩
    rintro (j | b)
    · have hc : X.c (X.j j) ∈ 𝒯.κ := by
        rw [aux_sym_3171.1, hXs.base]
        exact IntermediateField.subset_adjoin ℚ _ ⟨_, rfl⟩
      have h0 : 𝒯.D a (aux_sym_9697.y (Sum.inl j)) = 0 := 𝒯.vertical a _ hc
      beta_reduce
      rw [h0]
      exact AuxNs32.AuxNs1834.aux_lem_19447 _ (by omega)
    · have h1 : 𝒯.D a (aux_sym_9697.y (Sum.inr b)) = if a = b then 1 else 0 := by
        have h := 𝒯.dual a b
        rw [aux_sym_3171.2] at h
        exact h
      beta_reduce
      rw [h1]
      split_ifs
      · exact AuxNs32.AuxNs1824.aux_sym_10705 (by omega) (aux_lem_12297 _)
      · exact AuxNs32.AuxNs1834.aux_lem_19447 _ (by omega)
  have hderiv : ∀ a v, aux_sym_9536 (G g) aux_sym_3415 v → aux_sym_9536 (G (G g)) aux_sym_3415 (𝒯.D a v) := fun a v aux_sym_6589 =>
    h_step_10585 aux_sym_9697 (G g) (𝒯.D a) v (h_step_12033 a) aux_sym_6589
  have h_step_33174 : ∀ (p : B') k l, aux_sym_9536 (G (G (G (G (G (G g)))))) aux_sym_3415 (aux_sym_998 p l k) := by
    intro p k
    have hu0 : aux_sym_9536 g aux_sym_3415 (u'' p k) := hus _ _
    have hb : ∀ a, aux_sym_9536 (G (G (G g))) aux_sym_3415 (𝒯.D a (u'' p k) / u'' p k) := fun a => by
      rw [div_eq_mul_inv]
      have h1 := hderiv a _ (AuxNs32.AuxNs1824.aux_sym_10705 hA1 hu0)
      have h2 := (h_step_32240 aux_sym_9697 g _ _ hu0 hu0).2.2.2.1
      exact (h_step_32240 aux_sym_9697 (G (G g)) _ _ h1 (AuxNs32.AuxNs1824.aux_sym_10705 hA2 h2)).2.1
    have hN : ∀ a l, aux_sym_9536 (G (G (G g))) aux_sym_3415 (𝒯.D a (ι (x (t l)))) := fun a l =>
      AuxNs32.AuxNs1824.aux_sym_10705 aux_sym_5044 (hderiv a _ (AuxNs32.AuxNs1824.aux_sym_10705 hA1 (hxs _)))
    obtain ⟨c, h_step_50187, h_step_36952⟩ := sum_eq_of_card_lem_2 hG h_step_32240 hR aux_sym_9697 (G (G (G g)))
      (fun a l => 𝒯.D a (ι (x (t l)))) (fun a => 𝒯.D a (u'' p k) / u'' p k) (by simp; omega) hN hb
      ⟨fun l => aux_sym_998 p l k, fun a => (h_step_51146 p k a).symm⟩
    have heq : ∀ l, aux_sym_998 p l k = c l := by
      intro l
      have h0 := Fintype.linearIndependent_iff.mp hrows (fun l => aux_sym_998 p l k - c l) (by
        funext a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        calc ∑ l, aux_sym_998 p l k * 𝒯.D a (ι (x (t l))) = ∑ l, 𝒯.D a (ι (x (t l))) * aux_sym_998 p l k :=
              Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ = ∑ l, 𝒯.D a (ι (x (t l))) * c l := (h_step_51146 p k a).symm.trans (h_step_36952 a).symm
          _ = ∑ l, c l * 𝒯.D a (ι (x (t l))) := Finset.sum_congr rfl fun _ _ => mul_comm _ _) l
      exact sub_eq_zero.mp h0
    intro l
    rw [heq l]
    exact h_step_50187 l
  refine ⟨n', B', inferInstance, t, u'', aux_sym_998, h_step_961, hrows,
    fun p => ⟨?_, fun k => ⟨?_, hus _ _, fun l => ?_, fun a => h_step_51146 p k a⟩⟩, ?_⟩
  · rw [aux_sym_6395]
    exact (map_ne_zero _).mpr p.2
  · exact (map_ne_zero ι).mpr (aux_ne_zero_lem_170 (hjs p.1.1).1 _)
  · exact AuxNs32.AuxNs1824.aux_sym_10705 (h_step_36575 6 le_rfl (by norm_num)) (h_step_33174 p k l)
  intro F _ _ z hz a b
  have h_step_19002 : ∀ v, aux_sym_9536 (G' g) aux_sym_3415 v → v ∈ z.A := fun v aux_sym_6589 => hz v aux_sym_6589
  have hnz : ∀ (k : ℕ) v, v ≠ 0 → aux_sym_9536 k aux_sym_3415 v → G k ≤ G' g → v ∈ z.A ∧ z.val v ≠ 0 := by
    intro k v aux_sym_10642 aux_sym_6589 hk
    have hinv := (h_step_32240 aux_sym_9697 k v v aux_sym_6589 aux_sym_6589).2.2.2.1
    have hmem := h_step_19002 v (AuxNs32.AuxNs1824.aux_sym_10705 ((h_step_22516 k).trans hk) aux_sym_6589)
    exact ⟨hmem, (aux_sym_8946.AuxNs6893.aux_sym_63 z hmem (h_step_19002 _ (AuxNs32.AuxNs1824.aux_sym_10705 hk hinv)) aux_sym_10642).1⟩
  have h_step_45063 : G g ≤ G' g := h_step_36575 1 le_rfl (by norm_num)
  let aux_sym_10683 := aux_sym_9060 (algebraMap M K₁) z
  have h_step_8398 : ∀ v, aux_sym_10683.val v = z.val (algebraMap M K₁ v) := eq_of_ring_hom_lem_305 _ z
  have h_step_2847 : ∀ f ∈ 𝒢, f ∈ aux_sym_10683.A := fun f hf =>
    h_step_19002 _ (AuxNs32.AuxNs1824.aux_sym_10705 (h_step_36575 4 le_rfl (by norm_num)) (h_step_36256 f hf))
  obtain ⟨hψ, h_step_7688⟩ := hC F aux_sym_10683 h_step_2847
  have hj : ∀ β, z.val (ι (aux_sym_7846 aux_sym_1508 (u β))) ≠ 0 := fun β =>
    (hnz g _ ((map_ne_zero ι).mpr (hjs β).1) (hjs β).2 h_step_45063).2
  have hu0 : ∀ β i, z.val (ι (u β i)) ≠ 0 := fun β i =>
    (hnz g _ ((map_ne_zero ι).mpr (aux_ne_zero_lem_170 (hjs β).1 i)) (hus β i) h_step_45063).2
  obtain ⟨a', b', hab⟩ := compare F B B' (Fin n) (Fin n') S (fun β => z.val (ι (aux_sym_7846 aux_sym_1508 (u β))))
    (fun β i => z.val (ι (u β i))) (fun β => z.val (aux_sym_998 β).det) (fun β k => z.val (u'' β k))
    (fun c : S => z.val (algebraMap M K₁ c)) (aux_sym_10683.val ψ) (G (G (G g))) hψ hj hu0 (by
      intro w m hm hy β
      have hS : ∀ c ∈ S, w (aux_sym_10683.val c) ≤ m := fun c hc => by
        rw [h_step_8398]
        exact hy ⟨c, hc⟩
      obtain ⟨e, he0, he1, aux_sym_5187⟩ := h_step_7688 w m hm hS β
      have aux_sym_8036 : aux_sym_7846 aux_sym_10601 (ι' ∘ u β ∘ e) ≠ 0 := fun h0 => he0 (by
        rw [h0]
        exact AuxNs3406.aux_sym_290 aux_sym_10683)
      have h_step_4656 : aux_sym_10683.val (ι' (aux_sym_7846 aux_sym_1508 (u β))) = z.val (ι (aux_sym_7846 aux_sym_1508 (u β))) := by rw [h_step_8398, hι']
      have hdet' : aux_sym_10683.val (aux_sym_7846 aux_sym_10601 (ι' ∘ u β ∘ e)) = z.val (aux_sym_998 ⟨(β, e), aux_sym_8036⟩).det := by
        rw [h_step_8398, aux_sym_6395]
      refine ⟨⟨(β, e), aux_sym_8036⟩, fun i' => ⟨e i', rfl⟩, ?_, fun hw => ?_⟩
      · rw [h_step_4656, hdet'] at he1
        exact he1
      · have h2 := aux_sym_5187 hw
        rw [h_step_4656, hdet'] at h2
        exact h2) a b
  refine ⟨a', b', hab.trans ?_⟩
  set sc := ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))) with aux_sym_9897
  have h_step_48665 : 0 ≤ sc := Finset.sum_nonneg fun k _ => by
    unfold ht
    exact div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_step_22292 : ∀ k, algebraMap X.K K₁ (X.c k) ∈ z.A := fun k =>
    h_step_19002 _ (AuxNs32.AuxNs1824.aux_sym_10705 (hA1.trans h_step_45063) (hcs k))
  have h_step_43670 : ∀ c ∈ S, ht (z.val (algebraMap M K₁ c)) ≤ (G (G (G (G (G (G g))))) : ℝ) * (1 + sc) := by
    intro c hc
    have h_step_32676 := h_step_36256 c (h_step_32760 hc)
    have h_step_41900 : (c : K₁) ∈ gen (fun k => algebraMap X.K K₁ (X.c k)) := by
      have h : (c : K₁) ∈ h_step_19545.map M.val := (IntermediateField.mem_map _).mpr ⟨c, h_step_8165 c hc, rfl⟩
      rwa [IntermediateField.adjoin_map, ← Set.range_comp] at h
    obtain ⟨p, q, hp, hq, aux_sym_2439, hpq⟩ := h_step_20468 aux_sym_9697 (G (G (G (G g)))) X.γ (fun k => algebraMap X.K K₁ (X.c k))
      (c : K₁) ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G (G (G (G g))) by omega, by omega,
        fun k => AuxNs32.AuxNs1824.aux_sym_10705 (by omega) (hcs k)⟩ h_step_32676 h_step_41900
    have h_step_44194 : aux_sym_9536 (G (G (G (G (G (G g)))))) aux_sym_3415 (aeval (fun k => algebraMap X.K K₁ (X.c k)) q) :=
      (hR aux_sym_9697 (G (G (G (G (G g))))) X.γ).1 _ _ (fun k => AuxNs32.AuxNs1824.aux_sym_10705 (by omega) (hcs k))
        ⟨q, 1, hq, aux_sym_8946.AuxNs6893.aux_sym_413 _, by simp, by simp⟩
    obtain ⟨h_step_290, hqv⟩ := hnz _ _ aux_sym_2439 h_step_44194 (h_step_36575 7 le_rfl (by norm_num))
    have h_step_54585 : (c : K₁) ∈ z.A := h_step_19002 _ (AuxNs32.AuxNs1824.aux_sym_10705 (h_step_36575 4 le_rfl (by norm_num)) h_step_32676)
    obtain ⟨-, h_step_53659⟩ := aux_sym_8946.AuxNs6893.aux_sym_10227 z _ h_step_22292 q
    obtain ⟨-, h_step_35060⟩ := aux_sym_8946.AuxNs6893.aux_sym_10227 z _ h_step_22292 p
    have h_step_33019 : AuxNs6360 (G (G (G (G (G g))))) (fun k => z.val (algebraMap X.K K₁ (X.c k)))
        (z.val (c : K₁)) := by
      refine ⟨p, q, hp, hq, by rw [← h_step_53659]; exact hqv, ?_⟩
      rw [← h_step_53659, ← h_step_35060, ← aux_sym_8946.AuxNs6893.aux_lem_585 z h_step_290 h_step_54585, hpq]
    exact hquot _ F X.γ _ _ h_step_33019
  have h_step_31628 : (S.card : ℝ) ≤ G (G (G g)) := by exact_mod_cast (Finset.card_le_card h_step_32760).trans h𝒢.1
  have h_step_8519 : (0 : ℝ) ≤ (G (G (G (G (G (G g))))) : ℝ) * (1 + sc) := by positivity
  have hsum : ∑ c : S, ht (z.val (algebraMap M K₁ c)) ≤
      S.card * ((G (G (G (G (G (G g))))) : ℝ) * (1 + sc)) := by
    rw [Finset.sum_coe_sort S (fun c => ht (z.val (algebraMap M K₁ c))), ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul S _ _ h_step_43670
  have aux_sym_1276 : G (G (G g)) + G (G (G g)) * G (G (G (G (G (G g))))) ≤ G' g := by
    have aux_sym_10106 : G (G (G (G (G (G g))))) ≤ G^[6] g := le_rfl
    have h3 : G (G (G g)) ≤ G^[6] g := hG.up (show G (G (G g)) ≤ G^[3] g from le_rfl) (by norm_num)
    have hm := hG.aux_sym_351 h3 aux_sym_10106
    exact h_step_36575 8 (hG.aux_sym_266 (hG.up h3 (by norm_num)) hm) (by norm_num)
  have h_step_2030 : (G (G (G g)) : ℝ) + ∑ c : S, ht (z.val (algebraMap M K₁ c)) ≤ G' g * (1 + sc) := by
    calc (G (G (G g)) : ℝ) + ∑ c : S, ht (z.val (algebraMap M K₁ c))
        ≤ G (G (G g)) * (1 + sc) + G (G (G g)) * ((G (G (G (G (G (G g))))) : ℝ) * (1 + sc)) :=
          add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
            (hsum.trans (mul_le_mul_of_nonneg_right h_step_31628 h_step_8519))
      _ = ((G (G (G g)) + G (G (G g)) * G (G (G (G (G (G g))))) : ℕ) : ℝ) * (1 + sc) := by
          push_cast
          ring
      _ ≤ G' g * (1 + sc) := mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_1276) (by linarith)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h_step_2030 (Nat.cast_nonneg _))

end aux_sym_5167.V.AuxNs1934.aux_sym_340
