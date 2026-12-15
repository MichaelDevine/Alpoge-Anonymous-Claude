import Mathlib
import Proofs.ArtinGalois.DeductionArtinGaloisExistsPart3
import Proofs.ArtinGalois.DeductionArtinGaloisLin
import Proofs.ArtinGalois.DeductionArtinGaloisLePart2
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart16
import Proofs.CoreArithmetic.DeductionCoreArithmetic1248
import Proofs.CoreArithmetic.DeductionCoreArithmeticNonempty

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace Local2

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

open Deduction.ArtinGaloisNs1706.CoreArithmeticNs1882

private theorem lin_indep_eq_of_galois_lem (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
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
  have h_det_mem_hyp : (d : K) ≠ 0 := by exact_mod_cast hd
  have := hli.units_smul (fun _ => Units.mk0 (d : K) h_det_mem_hyp)
  convert this using 1
  funext τ
  rw [map_zsmul]
  show d • τ α₀ = (Units.mk0 (d : K) h_det_mem_hyp) • τ α₀
  rw [Units.smul_def, Units.val_mk0, Int.cast_smul_eq_zsmul]

private theorem artin_galois_eq_lem_2896 {G : Type*} [CommGroup G] (φ : G →* G) (i : ℕ)
    (x : Additive G) : (coreArithmeticDef_884 φ ^ i) x = Additive.ofMul (φ^[i] x.toMul) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ]
    show (coreArithmeticDef_884 φ ^ i) (coreArithmeticDef_884 φ x) = _
    rw [ih, Function.iterate_succ_apply]
    rfl

private theorem prod_mem_lem_60 {G : Type*} [CommGroup G] (φ : G →* G) (n : ℕ)
    (x : Additive G) :
    sumDef_608 (coreArithmeticDef_884 φ) n x = Additive.ofMul (∏ i ∈ Finset.range n, φ^[i] x.toMul) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.prod_range_succ, ofMul_mul, ← ih, ← artin_galois_eq_lem_2896]
    simp only [sumDef_608, Finset.sum_range_succ]
    rfl

private theorem artin_galois_eq_lem_984 {G : Type*} [CommGroup G] (φ : G →* G) (n : ℕ)
    (h : ∀ x, φ^[n] x = x) : coreArithmeticDef_884 φ ^ n = 1 := by
  refine AddMonoidHom.ext fun x => ?_
  exact (artin_galois_eq_lem_2896 φ n x).trans (by rw [h]; rfl)

private noncomputable def wittSubspaceDef_24 {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) : W →* W :=
  (φ.comp W.subtype).codRestrict W fun x => h x x.2

private theorem artin_galois_eq_lem_808 {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) (i : ℕ) (x : W) : ((wittSubspaceDef_24 φ W h)^[i] x : G) = φ^[i] x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

private theorem artin_galois_eq_of_prod_lem {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) (n : ℕ)
    (h0 : ∀ u ∈ W, φ u = u → ∃ w ∈ W, ∏ i ∈ Finset.range n, φ^[i] w = u)
    (h1 : ∀ u ∈ W, ∏ i ∈ Finset.range n, φ^[i] u = 1 → ∃ w ∈ W, u * φ w = w) :
    IsCoreArithmeticEqPred2728 (coreArithmeticDef_884 (wittSubspaceDef_24 φ W h)) n ∧ cardDef_8 (coreArithmeticDef_884 (wittSubspaceDef_24 φ W h)) n = 1 := by
  have hs0 : Subsingleton (CardStruct (coreArithmeticDef_884 (wittSubspaceDef_24 φ W h)) n) := by
    suffices hz : ∀ a : CardStruct (coreArithmeticDef_884 (wittSubspaceDef_24 φ W h)) n, a = 0 from
      ⟨fun a b => by rw [hz a, hz b]⟩
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      show (x : Additive W) ∈ AddMonoidHom.range (sumDef_608 (coreArithmeticDef_884 (wittSubspaceDef_24 φ W h)) n)
      have hx : (1 - coreArithmeticDef_884 (wittSubspaceDef_24 φ W h)) (x : Additive W) = 0 := x.2
      set u : W := Additive.toMul (x : Additive W) with hu
      have hxu : (x : Additive W) = Additive.ofMul u := rfl
      have hfix : wittSubspaceDef_24 φ W h u = u := by
        have h2 : u / wittSubspaceDef_24 φ W h u = 1 := congrArg Additive.toMul hx
        exact (div_eq_one.mp h2).symm
      have h_val_hyp_268 : φ (u : G) = u := congrArg Subtype.val hfix
      obtain ⟨w, hw, hwu⟩ := h0 u u.2 h_val_hyp_268
      refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
      refine (prod_mem_lem_60 _ n _).trans ?_
      rw [hxu]
      congr 1
      apply Subtype.ext
      rw [SubmonoidClass.coe_finsetProd]
      simp_rw [artin_galois_eq_lem_808]
      exact hwu
  have hs1 : Subsingleton (CoreArithmeticStruct458 (coreArithmeticDef_884 (wittSubspaceDef_24 φ W h)) n) := by
    suffices hz : ∀ a : CoreArithmeticStruct458 (coreArithmeticDef_884 (wittSubspaceDef_24 φ W h)) n, a = 0 from
      ⟨fun a b => by rw [hz a, hz b]⟩
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      show (x : Additive W) ∈ AddMonoidHom.range (1 - coreArithmeticDef_884 (wittSubspaceDef_24 φ W h))
      have hx : sumDef_608 (coreArithmeticDef_884 (wittSubspaceDef_24 φ W h)) n (x : Additive W) = 0 := x.2
      set u : W := Additive.toMul (x : Additive W) with hu
      have hxu : (x : Additive W) = Additive.ofMul u := rfl
      rw [show sumDef_608 (coreArithmeticDef_884 (wittSubspaceDef_24 φ W h)) n (x : Additive W) = _ from prod_mem_lem_60 _ n _] at hx
      have h2 : ∏ i ∈ Finset.range n, (wittSubspaceDef_24 φ W h)^[i] u = 1 := congrArg Additive.toMul hx
      have h3 : ∏ i ∈ Finset.range n, φ^[i] (u : G) = 1 := by
        have := congrArg Subtype.val h2
        rw [SubmonoidClass.coe_finsetProd] at this
        simp_rw [artin_galois_eq_lem_808] at this
        exact this
      obtain ⟨w, hw, hwu⟩ := h1 u u.2 h3
      refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
      rw [hxu]
      show Additive.ofMul (⟨w, hw⟩ / wittSubspaceDef_24 φ W h ⟨w, hw⟩ : W) = Additive.ofMul u
      congr 1
      apply Subtype.ext
      show w / φ w = u
      rw [div_eq_iff_eq_mul]
      exact hwu.symm
  refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
  rw [cardDef_8, Nat.card_of_subsingleton (0 : CardStruct (coreArithmeticDef_884 (wittSubspaceDef_24 φ W h)) n),
    Nat.card_of_subsingleton (0 : CoreArithmeticStruct458 (coreArithmeticDef_884 (wittSubspaceDef_24 φ W h)) n)]
  norm_num

private theorem artin_galois_eq_lem_5596 {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (hW : ∀ u ∈ W, φ u ∈ W) (n : ℕ) (hφ : ∀ u, φ^[n] u = u) :
    IsCoreArithmeticEqPred2728 (coreArithmeticDef_884 (wittSubspaceDef_24 φ W hW)) n →
      IsCoreArithmeticEqPred2728 (coreArithmeticDef_884 (QuotientGroup.map W W φ fun u hu => hW u hu)) n →
        IsCoreArithmeticEqPred2728 (coreArithmeticDef_884 φ) n ∧ cardDef_8 (coreArithmeticDef_884 φ) n =
          cardDef_8 (coreArithmeticDef_884 (wittSubspaceDef_24 φ W hW)) n *
            cardDef_8 (coreArithmeticDef_884 (QuotientGroup.map W W φ fun u hu => hW u hu)) n := by
  have hA : coreArithmeticDef_884 (wittSubspaceDef_24 φ W hW) ^ n = 1 :=
    artin_galois_eq_lem_984 _ n fun x => Subtype.ext ((artin_galois_eq_lem_808 φ W hW n x).trans (hφ x))
  have hB : coreArithmeticDef_884 φ ^ n = 1 := artin_galois_eq_lem_984 φ n hφ
  have core_arithmetic_le_of_exp_norm_lem : ∀ (i : ℕ) (u : G), (QuotientGroup.map W W φ fun u hu => hW u hu)^[i]
      (QuotientGroup.mk u : G ⧸ W) = QuotientGroup.mk (φ^[i] u) := by
    intro i
    induction i with
    | zero => intro u; rfl
    | succ i ih =>
      intro u
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
      rfl
  have hC : coreArithmeticDef_884 (QuotientGroup.map W W φ fun u hu => hW u hu) ^ n = 1 := by
    refine artin_galois_eq_lem_984 _ n fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H u => rw [core_arithmetic_le_of_exp_norm_lem, hφ]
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
  have hex := core_arithmetic_prop_of_inj_surj_lem (coreArithmeticDef_884 (wittSubspaceDef_24 φ W hW)) (coreArithmeticDef_884 φ)
    (coreArithmeticDef_884 (QuotientGroup.map W W φ fun u hu => hW u hu)) n (MonoidHom.toAdditive W.subtype)
    (MonoidHom.toAdditive (QuotientGroup.mk' W)) hf hg hfg (fun _ => rfl) (fun _ => rfl) hA hB hC
  exact hex.1

private theorem artin_galois_eq_lem_4744 {G H : Type*} [CommGroup G] [CommGroup H]
    (φ : G →* G) (W : Subgroup G) (hW : ∀ u ∈ W, φ u ∈ W)
    (ψ : H →* H) (ι : H →* G) (hι : ∀ y, φ (ι y) = ι (ψ y))
    (hsurj : ∀ x : G, ∃ y : H, ∃ w ∈ W, x = ι y * w) (n : ℕ)
    (hψ : ∀ w ∈ W.comap ι, ψ w ∈ W.comap ι) :
    (IsCoreArithmeticEqPred2728 (coreArithmeticDef_884 (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw)) n →
      IsCoreArithmeticEqPred2728 (coreArithmeticDef_884 (QuotientGroup.map W W φ fun u hu => hW u hu)) n) ∧
    cardDef_8 (coreArithmeticDef_884 (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw)) n =
      cardDef_8 (coreArithmeticDef_884 (QuotientGroup.map W W φ fun u hu => hW u hu)) n := by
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
  have he : ∀ a, MulEquiv.toAdditive e (coreArithmeticDef_884 (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw) a) =
      coreArithmeticDef_884 (QuotientGroup.map W W φ fun u hu => hW u hu) (MulEquiv.toAdditive e a) := by
    intro a
    show Additive.ofMul (e (QuotientGroup.map (W.comap ι) (W.comap ι) ψ (fun w hw => hψ w hw) (Additive.toMul a))) =
      Additive.ofMul (QuotientGroup.map W W φ (fun u hu => hW u hu) (e (Additive.toMul a)))
    congr 1
    generalize Additive.toMul a = q
    induction q using QuotientGroup.induction_on with
    | H y =>
      show (QuotientGroup.mk (ι (ψ y)) : G ⧸ W) = QuotientGroup.mk (φ (ι y))
      rw [hι]
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := core_arithmetic_nonempty_lem_6 _ _ n (MulEquiv.toAdditive e) he
  refine ⟨fun hf => ?_, ?_⟩
  · have := hf.1
    have := hf.2
    exact ⟨Finite.of_equiv _ e0.toEquiv, Finite.of_equiv _ e1.toEquiv⟩
  · unfold cardDef_8
    rw [Nat.card_congr e0.toEquiv, Nat.card_congr e1.toEquiv]

private theorem prod_mem_lem_112 (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    ∏ i ∈ Finset.range (orderOf σ), (arithmeticAction K M F σ)^[i] x = norm_integral_eq_of_measurable_lem K M F x := by
  classical
  unfold norm_integral_eq_of_measurable_lem
  refine Finset.prod_nbij (fun i => σ ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rw [Finset.coe_range]
    exact pow_injOn_Iio_orderOf
  · intro τ _
    obtain ⟨i, hi, hτ⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (hσ τ))
    exact ⟨i, hi, hτ⟩
  · intro i _
    exact (bij_abs_eq_lem σ i x).symm

private theorem artin_galois_eq_lem_2552 (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (i : ℕ) (u : (F ⊗[K] M)ˣ) :
    (((coreArithmeticDef_2570 K M F σ)^[i] u : (F ⊗[K] M)ˣ) : F ⊗[K] M) = (arithmeticAction K M F σ)^[i] u := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

theorem ideal_eq_lem_118 (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) :
    IsCoreArithmeticEqPred2728 (coreArithmeticDef_884 (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)) (orderOf σ) ∧
      cardDef_8 (coreArithmeticDef_884 (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)) (orderOf σ) =
        ((orderOf σ / idealCardIdealDef K M v.asIdeal : ℕ) : ℚ) := by
  classical
  obtain ⟨α, hα, hint⟩ := lin_indep_eq_of_galois_lem K M
  obtain ⟨c, h1, hmul⟩ := artin_galois_mem_of_lin_indep_lem_4 (v := v) α hα hint
  have hj : (c : ℤ) < (c : ℤ) + 1 := by omega
  have h_iff_hyp_44 := artin_galois_iff_of_lin_indep_lem_2 (v := v) α hα c hmul _ hj
  have h_step_hyp_29056 : ∀ u ∈ submoduleMatrixDef_18 K M v α ((c : ℤ) + 1),
      coreArithmeticDef_2570 K M (v.adicCompletion K) σ u ∈ submoduleMatrixDef_18 K M v α ((c : ℤ) + 1) := by
    intro u hu
    rw [h_iff_hyp_44] at hu ⊢
    have he : ((coreArithmeticDef_2570 K M (v.adicCompletion K) σ u : (v.adicCompletion K ⊗[K] M)ˣ) :
        v.adicCompletion K ⊗[K] M) - 1 =
        arithmeticAction K M (v.adicCompletion K) σ ((u : v.adicCompletion K ⊗[K] M) - 1) := by
      rw [map_sub, map_one]
      rfl
    rw [he]
    exact artin_galois_mem_lem_742 α σ _ _ hu
  have h_step_hyp_31066 : ∀ u, (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)^[orderOf σ] u = u := by
    intro u
    apply Units.ext
    rw [artin_galois_eq_lem_2552, ← bij_abs_eq_lem, pow_orderOf_eq_one, core_arithmetic_eq_lem_248]
  have h_le_hyp_13670 := artin_galois_exists_of_lin_indep_lem_2 (v := v) α hα c hmul _ hj σ hσ
  have h0 : ∀ u ∈ submoduleMatrixDef_18 K M v α ((c : ℤ) + 1), coreArithmeticDef_2570 K M (v.adicCompletion K) σ u = u →
      ∃ w ∈ submoduleMatrixDef_18 K M v α ((c : ℤ) + 1), ∏ i ∈ Finset.range (orderOf σ),
        (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)^[i] w = u := by
    intro u hu hfix
    have hact : arithmeticAction K M (v.adicCompletion K) σ u = u := congrArg Units.val hfix
    obtain ⟨w, hw, h_step_hyp_41738⟩ := h_le_hyp_13670.1 u ((h_iff_hyp_44 u).mp hu) hact
    refine ⟨w, (h_iff_hyp_44 w).mpr hw, Units.ext ?_⟩
    rw [Units.coe_prod]
    simp_rw [artin_galois_eq_lem_2552]
    rw [prod_mem_lem_112 K M _ σ hσ]
    exact h_step_hyp_41738
  have h_eq_hyp_8490 : ∀ u ∈ submoduleMatrixDef_18 K M v α ((c : ℤ) + 1), ∏ i ∈ Finset.range (orderOf σ),
      (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)^[i] u = 1 →
      ∃ w ∈ submoduleMatrixDef_18 K M v α ((c : ℤ) + 1), u * coreArithmeticDef_2570 K M (v.adicCompletion K) σ w = w := by
    intro u hu hp
    have hn1 : norm_integral_eq_of_measurable_lem K M (v.adicCompletion K) u = 1 := by
      rw [← prod_mem_lem_112 K M _ σ hσ]
      have h2 := congrArg Units.val hp
      rw [Units.coe_prod] at h2
      simp_rw [artin_galois_eq_lem_2552] at h2
      simpa using h2
    obtain ⟨w, hw, huw⟩ := h_le_hyp_13670.2 u ((h_iff_hyp_44 u).mp hu) hn1
    exact ⟨w, (h_iff_hyp_44 w).mpr hw, Units.ext (by rw [Units.val_mul]; exact huw)⟩
  have hb := artin_galois_prop_of_lin_indep_lem_4 (v := v) α hα hint c h1 hmul _ hj
  dsimp only at hb
  obtain ⟨hψ, h_prod_ne_zero_hyp_6, h_mem_hyp_1310⟩ := hb
  have hι : ∀ y : Mˣ, coreArithmeticDef_2570 K M (v.adicCompletion K) σ
      (Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom y) =
      Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom (Units.map (σ : M →* M) y) := by
    intro y
    apply Units.ext
    show arithmeticAction K M (v.adicCompletion K) σ (Algebra.TensorProduct.includeRight (y : M)) =
      Algebra.TensorProduct.includeRight (σ (y : M))
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
      matrix_sum_eq_lem_116]
  have hsurj : ∀ x : (v.adicCompletion K ⊗[K] M)ˣ, ∃ y : Mˣ, ∃ w ∈ submoduleMatrixDef_18 K M v α ((c : ℤ) + 1),
      x = Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom y * w := by
    intro x
    obtain ⟨y, w, hw, hx⟩ := artin_galois_exists_of_lin_indep_lem_6 (v := v) α hα c hmul _ hj x
    exact ⟨y, w, hw, Units.ext (by rw [Units.val_mul, hx]; rfl)⟩
  obtain ⟨h_finite_hyp_196, h_step_hyp_55964⟩ := artin_galois_eq_of_prod_lem _ _ h_step_hyp_29056 (orderOf σ) h0 h_eq_hyp_8490
  obtain ⟨h_step_hyp_9322, h_le_hyp_5894⟩ := artin_galois_eq_of_ideal_lem_20 σ hσ v.asIdeal v.isMaximal _ (hψ σ) h_prod_ne_zero_hyp_6 h_mem_hyp_1310
  obtain ⟨val_fld_5822, val_fld_6406⟩ := artin_galois_eq_lem_4744 _ _ h_step_hyp_29056 _ _ hι hsurj (orderOf σ) (hψ σ)
  obtain ⟨hfin, heq⟩ := artin_galois_eq_lem_5596 _ _ h_step_hyp_29056 (orderOf σ) h_step_hyp_31066 h_finite_hyp_196 (val_fld_5822 h_step_hyp_9322)
  exact ⟨hfin, by rw [heq, h_step_hyp_55964, ← val_fld_6406, h_le_hyp_5894, one_mul]⟩

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
