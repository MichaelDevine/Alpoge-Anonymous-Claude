import Mathlib
import Proofs.Galois.GaloisNumberFieldPlaceEq40
import Proofs.Galois.GaloisNumberFieldPlace31
import Proofs.Galois.GaloisNumberFieldPlaceLe7
import Proofs.Galois.GaloisNumberFieldPlaceEq42
import Proofs.General.CardEq5
import Proofs.Finset.FinsetSumProdNonempty

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace aux_sym_141

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

open AuxNs288.AuxNs3766.AuxNs3193

private theorem lin_indep_exists_of_galois_number_field_lem (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] :
    ∃ α : M, LinearIndependent K (fun τ : Gal(M/K) => τ α) ∧ IsIntegral ℤ α := by
  set α₀ := IsGalois.normalBasis K M 1 with hα₀
  have hli : LinearIndependent K (fun τ : Gal(M/K) => τ α₀) := by
    have := (IsGalois.normalBasis K M).linearIndependent
    convert this using 1
    funext τ
    exact (IsGalois.normalBasis_apply τ).symm
  obtain ⟨d, hd, hint⟩ := IsAlgebraic.exists_integral_multiple
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M |>.mpr (.of_finite ℚ α₀))
  refine ⟨d • α₀, ?_, hint⟩
  have h_step_2288 : (d : K) ≠ 0 := by exact_mod_cast hd
  have := hli.units_smul (fun _ => Units.mk0 (d : K) h_step_2288)
  convert this using 1
  funext τ
  rw [map_zsmul]
  show d • τ α₀ = (Units.mk0 (d : K) h_step_2288) • τ α₀
  rw [Units.smul_def, Units.val_mk0, Int.cast_smul_eq_zsmul]

private theorem aux_eq_lem_4793 {G : Type*} [CommGroup G] (φ : G →* G) (i : ℕ)
    (x : Additive G) : (auxDef_4181 φ ^ i) x = Additive.ofMul (φ^[i] x.toMul) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ]
    show (auxDef_4181 φ ^ i) (auxDef_4181 φ x) = _
    rw [ih, Function.iterate_succ_apply]
    rfl

private theorem finset_prod_eq_lem_2 {G : Type*} [CommGroup G] (φ : G →* G) (n : ℕ)
    (x : Additive G) :
    finsetSumDef_149 (auxDef_4181 φ) n x = Additive.ofMul (∏ i ∈ Finset.range n, φ^[i] x.toMul) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.prod_range_succ, ofMul_mul, ← ih, ← aux_eq_lem_4793]
    simp only [finsetSumDef_149, Finset.sum_range_succ]
    rfl

private theorem aux_eq_lem_1705 {G : Type*} [CommGroup G] (φ : G →* G) (n : ℕ)
    (h : ∀ x, φ^[n] x = x) : auxDef_4181 φ ^ n = 1 := by
  refine AddMonoidHom.ext fun x => ?_
  exact (aux_eq_lem_4793 φ n x).trans (by rw [h]; rfl)

private noncomputable def aux_decl_284 {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) : W →* W :=
  (φ.comp W.subtype).codRestrict W fun x => h x x.2

private theorem eq_of_subgroup_lem_4 {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) (i : ℕ) (x : W) : ((aux_decl_284 φ W h)^[i] x : G) = φ^[i] x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

private theorem eq_of_subgroup_finset_lem {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) (n : ℕ)
    (h0 : ∀ u ∈ W, φ u = u → ∃ w ∈ W, ∏ i ∈ Finset.range n, φ^[i] w = u)
    (h1 : ∀ u ∈ W, ∏ i ∈ Finset.range n, φ^[i] u = 1 → ∃ w ∈ W, u * φ w = w) :
    auxDef_12612 (auxDef_4181 (aux_decl_284 φ W h)) n ∧ cardDef_7 (auxDef_4181 (aux_decl_284 φ W h)) n = 1 := by
  have hs0 : Subsingleton (auxDef_6 (auxDef_4181 (aux_decl_284 φ W h)) n) := by
    suffices hz : ∀ a : auxDef_6 (auxDef_4181 (aux_decl_284 φ W h)) n, a = 0 from
      ⟨fun a b => by rw [hz a, hz b]⟩
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      show (x : Additive W) ∈ AddMonoidHom.range (finsetSumDef_149 (auxDef_4181 (aux_decl_284 φ W h)) n)
      have hx : (1 - auxDef_4181 (aux_decl_284 φ W h)) (x : Additive W) = 0 := x.2
      set u : W := Additive.toMul (x : Additive W) with hu
      have hxu : (x : Additive W) = Additive.ofMul u := rfl
      have hfix : aux_decl_284 φ W h u = u := by
        have h2 : u / aux_decl_284 φ W h u = 1 := congrArg Additive.toMul hx
        exact (div_eq_one.mp h2).symm
      have h_step_43676 : φ (u : G) = u := congrArg Subtype.val hfix
      obtain ⟨w, hw, hwu⟩ := h0 u u.2 h_step_43676
      refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
      refine (finset_prod_eq_lem_2 _ n _).trans ?_
      rw [hxu]
      congr 1
      apply Subtype.ext
      rw [SubmonoidClass.coe_finsetProd]
      simp_rw [eq_of_subgroup_lem_4]
      exact hwu
  have hs1 : Subsingleton (auxDef_12638 (auxDef_4181 (aux_decl_284 φ W h)) n) := by
    suffices hz : ∀ a : auxDef_12638 (auxDef_4181 (aux_decl_284 φ W h)) n, a = 0 from
      ⟨fun a b => by rw [hz a, hz b]⟩
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      show (x : Additive W) ∈ AddMonoidHom.range (1 - auxDef_4181 (aux_decl_284 φ W h))
      have hx : finsetSumDef_149 (auxDef_4181 (aux_decl_284 φ W h)) n (x : Additive W) = 0 := x.2
      set u : W := Additive.toMul (x : Additive W) with hu
      have hxu : (x : Additive W) = Additive.ofMul u := rfl
      rw [show finsetSumDef_149 (auxDef_4181 (aux_decl_284 φ W h)) n (x : Additive W) = _ from finset_prod_eq_lem_2 _ n _] at hx
      have h2 : ∏ i ∈ Finset.range n, (aux_decl_284 φ W h)^[i] u = 1 := congrArg Additive.toMul hx
      have h3 : ∏ i ∈ Finset.range n, φ^[i] (u : G) = 1 := by
        have := congrArg Subtype.val h2
        rw [SubmonoidClass.coe_finsetProd] at this
        simp_rw [eq_of_subgroup_lem_4] at this
        exact this
      obtain ⟨w, hw, hwu⟩ := h1 u u.2 h3
      refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
      rw [hxu]
      show Additive.ofMul (⟨w, hw⟩ / aux_decl_284 φ W h ⟨w, hw⟩ : W) = Additive.ofMul u
      congr 1
      apply Subtype.ext
      show w / φ w = u
      rw [div_eq_iff_eq_mul]
      exact hwu.symm
  refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
  rw [cardDef_7, Nat.card_of_subsingleton (0 : auxDef_6 (auxDef_4181 (aux_decl_284 φ W h)) n),
    Nat.card_of_subsingleton (0 : auxDef_12638 (auxDef_4181 (aux_decl_284 φ W h)) n)]
  norm_num

private theorem subgroup_lem_4 {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (hW : ∀ u ∈ W, φ u ∈ W) (n : ℕ) (hφ : ∀ u, φ^[n] u = u) :
    auxDef_12612 (auxDef_4181 (aux_decl_284 φ W hW)) n →
      auxDef_12612 (auxDef_4181 (QuotientGroup.map W W φ fun u hu => hW u hu)) n →
        auxDef_12612 (auxDef_4181 φ) n ∧ cardDef_7 (auxDef_4181 φ) n =
          cardDef_7 (auxDef_4181 (aux_decl_284 φ W hW)) n *
            cardDef_7 (auxDef_4181 (QuotientGroup.map W W φ fun u hu => hW u hu)) n := by
  have hA : auxDef_4181 (aux_decl_284 φ W hW) ^ n = 1 :=
    aux_eq_lem_1705 _ n fun x => Subtype.ext ((eq_of_subgroup_lem_4 φ W hW n x).trans (hφ x))
  have hB : auxDef_4181 φ ^ n = 1 := aux_eq_lem_1705 φ n hφ
  have aux_sym_6565 : ∀ (i : ℕ) (u : G), (QuotientGroup.map W W φ fun u hu => hW u hu)^[i]
      (QuotientGroup.mk u : G ⧸ W) = QuotientGroup.mk (φ^[i] u) := by
    intro i
    induction i with
    | zero => intro u; rfl
    | succ i ih =>
      intro u
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
      rfl
  have hC : auxDef_4181 (QuotientGroup.map W W φ fun u hu => hW u hu) ^ n = 1 := by
    refine aux_eq_lem_1705 _ n fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H u => rw [aux_sym_6565, hφ]
  have hf : Function.Injective (MonoidHom.toAdditive W.subtype) := by
    intro a b hab
    exact congrArg Additive.ofMul (Subtype.ext hab)
  have hg : Function.Surjective (MonoidHom.toAdditive (QuotientGroup.mk' W)) := by
    intro q
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective W (Additive.toMul q)
    exact ⟨Additive.ofMul u, congrArg Additive.ofMul hu⟩
  have hfg : Function.Exact (MonoidHom.toAdditive W.subtype)
      (MonoidHom.toAdditive (QuotientGroup.mk' W)) := by
    intro y
    constructor
    · intro hy
      have hy' : (QuotientGroup.mk' W (Additive.toMul y)) = 1 := congrArg Additive.toMul hy
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hy'
      exact ⟨Additive.ofMul ⟨_, hy'⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr (Additive.toMul x).2)
  have hex := aux_eq_lem_7582 (auxDef_4181 (aux_decl_284 φ W hW)) (auxDef_4181 φ)
    (auxDef_4181 (QuotientGroup.map W W φ fun u hu => hW u hu)) n (MonoidHom.toAdditive W.subtype)
    (MonoidHom.toAdditive (QuotientGroup.mk' W)) hf hg hfg (fun _ => rfl) (fun _ => rfl) hA hB hC
  exact hex.1

private theorem subgroup_comap_lem {G H : Type*} [CommGroup G] [CommGroup H]
    (φ : G →* G) (W : Subgroup G) (hW : ∀ u ∈ W, φ u ∈ W)
    (ψ : H →* H) (ι : H →* G) (hι : ∀ y, φ (ι y) = ι (ψ y))
    (hsurj : ∀ x : G, ∃ y : H, ∃ w ∈ W, x = ι y * w) (n : ℕ)
    (hψ : ∀ w ∈ W.comap ι, ψ w ∈ W.comap ι) :
    (auxDef_12612 (auxDef_4181 (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw)) n →
      auxDef_12612 (auxDef_4181 (QuotientGroup.map W W φ fun u hu => hW u hu)) n) ∧
    cardDef_7 (auxDef_4181 (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw)) n =
      cardDef_7 (auxDef_4181 (QuotientGroup.map W W φ fun u hu => hW u hu)) n := by
  have hs : Function.Surjective ((QuotientGroup.mk' W).comp ι) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨y, w, hw, rfl⟩ := hsurj x
      refine ⟨y, ?_⟩
      show (QuotientGroup.mk (ι y) : G ⧸ W) = QuotientGroup.mk (ι y * w)
      rw [QuotientGroup.eq, inv_mul_cancel_left]
      exact hw
  have hk : W.comap ι = ((QuotientGroup.mk' W).comp ι).ker := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  let e : H ⧸ W.comap ι ≃* G ⧸ W := (QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hs)
  have he : ∀ a, MulEquiv.toAdditive e (auxDef_4181 (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw) a) =
      auxDef_4181 (QuotientGroup.map W W φ fun u hu => hW u hu) (MulEquiv.toAdditive e a) := by
    intro a
    show Additive.ofMul (e (QuotientGroup.map (W.comap ι) (W.comap ι) ψ (fun w hw => hψ w hw) (Additive.toMul a))) =
      Additive.ofMul (QuotientGroup.map W W φ (fun u hu => hW u hu) (e (Additive.toMul a)))
    congr 1
    generalize Additive.toMul a = q
    induction q using QuotientGroup.induction_on with
    | H y =>
      show (QuotientGroup.mk (ι (ψ y)) : G ⧸ W) = QuotientGroup.mk (φ (ι y))
      rw [hι]
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := aux_nonempty_lem_8 _ _ n (MulEquiv.toAdditive e) he
  refine ⟨fun hf => ?_, ?_⟩
  · have := hf.1
    have := hf.2
    exact ⟨Finite.of_equiv _ e0.toEquiv, Finite.of_equiv _ e1.toEquiv⟩
  · unfold cardDef_7
    rw [Nat.card_congr e0.toEquiv, Nat.card_congr e1.toEquiv]

private theorem finset_prod_eq_of_alg_hom_lem_2 (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    ∏ i ∈ Finset.range (orderOf σ), (aux_sym_47 K M F σ)^[i] x = aux_sym_2804 K M F x := by
  classical
  unfold aux_sym_2804
  refine Finset.prod_nbij (fun i => σ ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rw [Finset.coe_range]
    exact pow_injOn_Iio_orderOf
  · intro τ _
    obtain ⟨i, hi, hτ⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (hσ τ))
    exact ⟨i, hi, hτ⟩
  · intro i _
    exact (aux_lem_631 σ i x).symm

private theorem eq_of_alg_hom_lem_73 (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (i : ℕ) (u : (F ⊗[K] M)ˣ) :
    (((algHomDef_245 K M F σ)^[i] u : (F ⊗[K] M)ˣ) : F ⊗[K] M) = (aux_sym_47 K M F σ)^[i] u := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

theorem of_subgroup_lem_4 (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) :
    auxDef_12612 (auxDef_4181 (algHomDef_245 K M (v.adicCompletion K) σ)) (orderOf σ) ∧
      cardDef_7 (auxDef_4181 (algHomDef_245 K M (v.adicCompletion K) σ)) (orderOf σ) =
        ((orderOf σ / idealCardDef K M v.asIdeal : ℕ) : ℚ) := by
  classical
  obtain ⟨α, hα, hint⟩ := lin_indep_exists_of_galois_number_field_lem K M
  obtain ⟨c, h1, hmul⟩ := mem_of_lin_indep_lem_2 (v := v) α hα hint
  have hj : (c : ℤ) < (c : ℤ) + 1 := by omega
  have h_step_23287 := aux_sym_5644 (v := v) α hα c hmul _ hj
  have h_step_25684 : ∀ u ∈ auxDef_13256 K M v α ((c : ℤ) + 1),
      algHomDef_245 K M (v.adicCompletion K) σ u ∈ auxDef_13256 K M v α ((c : ℤ) + 1) := by
    intro u hu
    rw [h_step_23287] at hu ⊢
    have he : ((algHomDef_245 K M (v.adicCompletion K) σ u : (v.adicCompletion K ⊗[K] M)ˣ) :
        v.adicCompletion K ⊗[K] M) - 1 =
        aux_sym_47 K M (v.adicCompletion K) σ ((u : v.adicCompletion K ⊗[K] M) - 1) := by
      rw [map_sub, map_one]
      rfl
    rw [he]
    exact aux_mem_lem_1461 α σ _ _ hu
  have h_step_27410 : ∀ u, (algHomDef_245 K M (v.adicCompletion K) σ)^[orderOf σ] u = u := by
    intro u
    apply Units.ext
    rw [eq_of_alg_hom_lem_73, ← aux_lem_631, pow_orderOf_eq_one, aux_sym_324]
  have h_step_49466 := eq_of_lin_indep_subgroup_lem (v := v) α hα c hmul _ hj σ hσ
  have h0 : ∀ u ∈ auxDef_13256 K M v α ((c : ℤ) + 1), algHomDef_245 K M (v.adicCompletion K) σ u = u →
      ∃ w ∈ auxDef_13256 K M v α ((c : ℤ) + 1), ∏ i ∈ Finset.range (orderOf σ),
        (algHomDef_245 K M (v.adicCompletion K) σ)^[i] w = u := by
    intro u hu hfix
    have hact : aux_sym_47 K M (v.adicCompletion K) σ u = u := congrArg Units.val hfix
    obtain ⟨w, hw, h_step_36821⟩ := h_step_49466.1 u ((h_step_23287 u).mp hu) hact
    refine ⟨w, (h_step_23287 w).mpr hw, Units.ext ?_⟩
    rw [Units.coe_prod]
    simp_rw [eq_of_alg_hom_lem_73]
    rw [finset_prod_eq_of_alg_hom_lem_2 K M _ σ hσ]
    exact h_step_36821
  have h_step_48525 : ∀ u ∈ auxDef_13256 K M v α ((c : ℤ) + 1), ∏ i ∈ Finset.range (orderOf σ),
      (algHomDef_245 K M (v.adicCompletion K) σ)^[i] u = 1 →
      ∃ w ∈ auxDef_13256 K M v α ((c : ℤ) + 1), u * algHomDef_245 K M (v.adicCompletion K) σ w = w := by
    intro u hu hp
    have hn1 : aux_sym_2804 K M (v.adicCompletion K) u = 1 := by
      rw [← finset_prod_eq_of_alg_hom_lem_2 K M _ σ hσ]
      have h2 := congrArg Units.val hp
      rw [Units.coe_prod] at h2
      simp_rw [eq_of_alg_hom_lem_73] at h2
      simpa using h2
    obtain ⟨w, hw, huw⟩ := h_step_49466.2 u ((h_step_23287 u).mp hu) hn1
    exact ⟨w, (h_step_23287 w).mpr hw, Units.ext (by rw [Units.val_mul]; exact huw)⟩
  have hb := subgroup_of_lin_indep_lem (v := v) α hα hint c h1 hmul _ hj
  dsimp only at hb
  obtain ⟨hψ, h_step_30850, h_step_15942⟩ := hb
  have hι : ∀ y : Mˣ, algHomDef_245 K M (v.adicCompletion K) σ
      (Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom y) =
      Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom (Units.map (σ : M →* M) y) := by
    intro y
    apply Units.ext
    show aux_sym_47 K M (v.adicCompletion K) σ (Algebra.TensorProduct.includeRight (y : M)) =
      Algebra.TensorProduct.includeRight (σ (y : M))
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
      aux_eq_lem_9421]
  have hsurj : ∀ x : (v.adicCompletion K ⊗[K] M)ˣ, ∃ y : Mˣ, ∃ w ∈ auxDef_13256 K M v α ((c : ℤ) + 1),
      x = Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom y * w := by
    intro x
    obtain ⟨y, w, hw, hx⟩ := eq_of_lin_indep_lem_7 (v := v) α hα c hmul _ hj x
    exact ⟨y, w, hw, Units.ext (by rw [Units.val_mul, hx]; rfl)⟩
  obtain ⟨h_step_47003, h_step_49558⟩ := eq_of_subgroup_finset_lem _ _ h_step_25684 (orderOf σ) h0 h_step_48525
  obtain ⟨h_step_8187, h_step_21208⟩ := subgroup_eq_of_ideal_i_inf_lem σ hσ v.asIdeal v.isMaximal _ (hψ σ) h_step_30850 h_step_15942
  obtain ⟨aux_sym_9572, aux_sym_10464⟩ := subgroup_comap_lem _ _ h_step_25684 _ _ hι hsurj (orderOf σ) (hψ σ)
  obtain ⟨hfin, heq⟩ := subgroup_lem_4 _ _ h_step_25684 (orderOf σ) h_step_27410 h_step_47003 (aux_sym_9572 h_step_8187)
  exact ⟨hfin, by rw [heq, h_step_49558, ← aux_sym_10464, h_step_21208, one_mul]⟩

end aux_sym_141

end AuxNs5869

end AuxNs3766

end AuxNs288
