import Proofs.ArtinGalois.ArtinGaloisNs2422ArtinGaloisNs1006

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.ArtinGaloisNs2422.K
open MatrixLinearNs2372.F CoreArithmeticNs1418.FinitelyGeneratedOfDegree CoreArithmeticNs1418.CoreArithmeticNs1604 MvPolynomial IntermediateField
open MatrixLinearNs2372 (ConvexMeasureNs1122)
structure SchemesCurvesNs450 : Prop where
  val_fld_3218 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448
  val_fld_6430 : MatrixLinearNs2372.F.IsAbsExistsPred170
  val_fld_2068 : MatrixLinearNs2372.F.CoreArithmeticNs124
  val_fld_1576 : MatrixLinearNs2372.F.CoreArithmeticNs234
  val_fld_1230 : MatrixLinearNs2372.F.PolynomialRingsNs1298
  val_fld_4112 : MatrixLinearNs2372.F.ArtinGaloisStruct496
  val_fld_2810 : MatrixLinearNs2372.F.WittSubspaceWeightNs10
  val_fld_3504 : MatrixLinearNs2372.F.BinaryPolynomial
  val_fld_6206 : MatrixLinearNs2372.F.MatrixLinearNs1854
  val_fld_4468 : MatrixLinearNs2372.F.ArtinGaloisNs2836
  val_fld_460 : MatrixLinearNs2372.F.InjStruct50
variable {D z w : ℕ} {K : Subfield ℂ} {ζ : ℂ}
theorem artin_galois_prop_lem_374 (hz : 0 < z) (hζ : ζ ∈ K) (A : Type) [Field A] [Algebra A ℂ] (s : Fin w → ℂ)
    (h : ∀ L : IntermediateField A ℂ, (K : Set ℂ) ⊆ L ∧ ∀ i, s i ∈ L) : GeneralPosition A z (artinGaloisDef_162 K ζ s) := by
  obtain ⟨L, h1, h2, -⟩ := polynomial_rings_eq_lem_1064 (A := A) hz (one_pow z)
  refine ⟨L, h1, h2, (Subfield.closure_le (t := L.toSubfield)).2 (Set.union_subset (Set.union_subset (h L).1
    (Set.singleton_subset_iff.2 ((h L).1 hζ))) ?_)⟩
  rintro _ ⟨i, rfl⟩
  exact (h L).2 i

theorem artin_galois_exists_lem_374 (hK : ArtinGaloisNs1006 D K) (hz : 0 < z) (hζ : ζ ∈ K) {s : Fin w → ℂ} (hs : AlgebraicIndependent K s) :
    ∃ (r : ℕ) (b : Fin r → ℂ), AlgebraicIndependent ℚ b ∧ GeneralPosition (adjoin ℚ (Set.range b)) (D * z) (artinGaloisDef_162 K ζ s) := by
  obtain ⟨r, t, ht, cardSumDef_10, hG⟩ := hK
  have hle : Algebra.adjoin ℚ (Set.range t) ≤ (K.toIntermediateField fun q => by simp).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact cardSumDef_10 i)
  letI : Algebra (Algebra.adjoin ℚ (Set.range t)) K :=
    ((algebraMap (Algebra.adjoin ℚ (Set.range t)) ℂ).codRestrict K fun a => hle a.2).toAlgebra
  haveI : IsScalarTower (Algebra.adjoin ℚ (Set.range t)) K ℂ := .of_algebraMap_eq fun _ => rfl
  have hi := AlgebraicIndependent.sumElim_iff.2
    ⟨ht, AlgebraicIndependent.restrictScalars (K := K) (fun a b h => Subtype.ext (congrArg (fun x : K => (x : ℂ)) h)) hs⟩
  refine ⟨_, Sum.elim s t ∘ finSumFinEquiv.symm, hi.comp _ (Equiv.injective _), ?_⟩
  rw [(Equiv.surjective _).range_comp, Set.Sum.elim_range]
  refine (hG.over fun a => ⟨⟨a, adjoin.mono _ _ _ Set.subset_union_right a.2⟩, rfl⟩).trans fun L hL =>
    artin_galois_prop_lem_374 hz hζ L s fun L' => ⟨fun a ha => L'.algebraMap_mem ⟨a, hL ha⟩, fun i => L'.algebraMap_mem
      ⟨s i, L.algebraMap_mem ⟨s i, subset_adjoin _ _ (.inl ⟨i, rfl⟩)⟩⟩⟩

variable (f : SchemesCurvesNs450) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {PolynomialRingsNs272 : Set A → Prop}
  {sp : A → Set A} {CoreArithmeticNs2664 : Set A → ℕ → Prop} (hM : ArtinGaloisNs80 X θ 𝒯) (hS : Spec X θ PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ) (hz : 0 < z) (hζ : ζ ∈ K)
  (hK : ArtinGaloisNs1006 D K) {δ : ℕ} {V : Set A} (hV : PolynomialRingsNs2300 X θ K δ V)
include f hM

theorem abs_le_lem_20 {W : Set A} (hW : Subvariety X (polynomial_rings_iff_lem_218 θ) W) : dim X (polynomial_rings_iff_lem_218 θ) W ≤ Fintype.card κ := by
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (hM.ne τ (by obtain ⟨T, -, rfl⟩ := hW.1; exact hτ.1))
  rw [(f.val_fld_4112 A κ X θ 𝒯 hM).2 W c hW ⟨τ, hτ, hc⟩]
  exact (f.val_fld_2068 κ _ (((f.val_fld_1576 A κ X θ 𝒯 hM).2 c).1 W hW ⟨τ, hτ, hc⟩).1).2.1

include hS hK hV
theorem polynomial_rings_exists_of_ideal_prime_lem_4 {W : Set A} (hW : Optimal X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W) : ∃ p ∈ X, core_arithmetic_eq_lem_236 X θ (AlgClosureLoc6 K) p = W := by
  have := hK.artin_galois_eq_lem_132
  have hac := core_arithmetic_prop_lem_2574 K
  have hN := f.val_fld_2810 A X (polynomial_rings_iff_lem_218 θ) (f.val_fld_4112 A κ X θ 𝒯 hM).1
  obtain ⟨p, hpW, h_step_hyp_50406⟩ := (f.val_fld_3504 A κ X θ 𝒯 hM).1 W (AlgClosureLoc6 K) hW.1 (Set.countable_coe_iff.mp (core_arithmetic_prop_lem_3812 K))
  have hpX : p ∈ X := (h_step_hyp_50406 hpW).1
  have hsub := ((f.val_fld_3504 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (AlgClosureLoc6 K) hac p hpX).1
  have h_eq_hyp_1636 := ((f.val_fld_6206 A κ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ hM hS).2.1 (AlgClosureLoc6 K) hac p hpX).2
  refine ⟨p, hpX, by_contra fun coeff_ne_zero_of_val_lem => ?_⟩
  have hlt : W ⊂ core_arithmetic_eq_lem_236 X θ (AlgClosureLoc6 K) p := lt_of_le_of_ne h_step_hyp_50406 (Ne.symm coeff_ne_zero_of_val_lem)
  have h1 := hW.2.2 _ hsub hlt fun τ hτ => by
    obtain ⟨T, hT, h_mem_hyp_3372⟩ := hV.submodule_mem_lem_6 artin_galois_le_lem_2678
    have hp := hW.2.1 hpW
    rw [h_mem_hyp_3372] at hp ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp.2 f hf)⟩
  have h4 := (hN.2.2.2.2 W hW.1).2 _ hsub hlt
  rw [h_eq_hyp_1636 W hpW h_step_hyp_50406, h_eq_hyp_1636 _ (h_step_hyp_50406 hpW) subset_rfl] at h1
  omega

variable {b n C d₀ : ℕ} (hb : 0 < b) (hX : ∀ d, ∀ p ∈ X, PolynomialRingsDegreesNs ⊥ d (θ p) → ∃ N ≤ b * d ^ b, CoreArithmeticNs2664 (sp p) N)
  (hO : IsCardExistsPred92 X θ sp CoreArithmeticNs2664 (δ + 1) n C) (hd : ∀ d, d ^ n ≤ C ^ n * (b * (D * z * d) ^ b) → d ≤ d₀)
include hz hζ hb hX hO hd

theorem core_arithmetic_nonempty_lem {p : A} (hp : p ∈ X) (hW : Optimal X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V (core_arithmetic_eq_lem_236 X θ (AlgClosureLoc6 K) p)) (hw : dim X (polynomial_rings_iff_lem_218 θ) (core_arithmetic_eq_lem_236 X θ (AlgClosureLoc6 K) p) = w)
    {c₀ : κ} (hc : θ p c₀ ≠ 0) {j : Fin w → κ} {s : Fin w → ℂ} (hj : linear_recurrence_le_lem θ c₀ p ∘ j = s) (hs : AlgebraicIndependent K s) :
    p ∈ {τ ∈ V | ∀ i, θ τ (j i) = s i * θ τ c₀} ∧ ¬ CoreArithmeticNs78 X θ sp {τ ∈ V | ∀ i, θ τ (j i) = s i * θ τ c₀} p ∧
      PolynomialRingsDegreesNs (artinGaloisDef_162 K ζ s) d₀ (θ p) ∧ ∃ N ≤ b * (D * z * d₀) ^ b, CoreArithmeticNs2664 (sp p) N := by
  classical
  subst hw hj
  have := hK.artin_galois_eq_lem_132
  have hac := core_arithmetic_prop_lem_2574 K
  obtain ⟨r, t, ht, hG⟩ := artin_galois_exists_lem_374 hK hz hζ hs
  have h_eq_hyp_9468 : ∀ d, ∀ q ∈ X, PolynomialRingsDegreesNs (artinGaloisDef_162 K ζ (linear_recurrence_le_lem θ c₀ p ∘ j)) d (θ q) → ∃ N ≤ b * (D * z * d) ^ b, CoreArithmeticNs2664 (sp q) N :=
    fun d q hq h_diff_hyp_96 => WittSubspaceNs26.finrank_exists_lem_66 f.val_fld_1576 f.val_fld_1230 f.val_fld_3504 hM hS (hX _) (fun x c G h1 ⟨L, a1, a2, a3⟩ h2 h3 => by
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (artin_galois_prop_lem_1864 (B := Set.range x) hG ⟨L, a1, a2, by
        rintro _ ⟨i, rfl⟩
        simpa [h1] using a3 c i⟩).IsProdAbsSumPropPred
      exact MatrixLinearNs20.spec f.val_fld_460 ht x _ G mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 h2 h3) hq h_diff_hyp_96
  have hpV : p ∈ {τ ∈ V | ∀ i, θ τ (j i) = (linear_recurrence_le_lem θ c₀ p ∘ j) i * θ τ c₀} :=
    ⟨hW.2.1 ⟨hp, fun _ _ h => h⟩, fun i => (div_mul_cancel₀ _ hc).symm⟩
  have hnj := f.val_fld_4468 A κ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ hM hS (AlgClosureLoc6 K) (core_arithmetic_prop_lem_3812 K) hac V (hV.submodule_mem_lem_6 artin_galois_le_lem_2678) p hp hW c₀ j hc
    (artin_galois_iff_lem_350.2 hs)
  have h_mem_hyp_1624 : ∀ c, linear_recurrence_le_lem θ c₀ p c ∈ algebraicClosure (artinGaloisDef_162 K ζ (linear_recurrence_le_lem θ c₀ p ∘ j)) ℂ := fun c => by
    refine core_arithmetic_mem_lem_456 (K := AlgClosureLoc6 K) _
      (fun k hk => core_arithmetic_prop_lem_2166 (artin_galois_le_lem_1656 _) (mem_algebraicClosure_iff.1 hk)) (artin_galois_mem_lem_828 _) (artin_galois_iff_lem_350.2 hs) _ fun hi => ?_
    have hle := ((((f.val_fld_3504 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (AlgClosureLoc6 K) hac p hp).2 c₀ hc).2 _).2
      ⟨Fin.cons c j, by rw [Fin.comp_cons]; exact hi⟩
    omega
  obtain ⟨d, σ, h_val_hyp_156, h_step_hyp_17474, hpd, h_step_hyp_33822⟩ := (f.val_fld_6430 _ (artin_galois_eq_lem_5146 (linear_recurrence_le_lem θ c₀ p ∘ j))).2.2 κ (θ p) (hM.ne p hp) fun c₁ c => by
    rw [← WittSubspaceNs26.schemes_curves_eq_lem_1602 hc]
    exact mem_algebraicClosure_iff.1 (div_mem (h_mem_hyp_1624 c) (h_mem_hyp_1624 c₁))
  have h_step_hyp_36400 : ∀ i, σ i ζ = ζ := fun i => h_val_hyp_156 i ζ (Subfield.subset_closure (.inl (.inr rfl)))
  choose q hq h_step_hyp_50234 using fun i => hS.galois_mem_lem_4 (σ i) (h_step_hyp_36400 i) p hp
  have hqV := fun i => ((((f.val_fld_6206 A κ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ hM hS).2.2 (σ i) (h_step_hyp_36400 i)).2 p (q i) (hq i)).2 _ (h_val_hyp_156 i)).2 _
    ((hV.abs_le_lem_6 _ (artin_galois_le_lem_1656 _) c₀ j _ (artin_galois_mem_lem_828 _)).submodule_mem_lem_6 subset_rfl)
  have hinj : ∀ i i', ConvexMeasureNs1122 (θ (q i)) (θ (q i')) → i = i' := fun i i' h =>
    h_step_hyp_33822 i i' (artin_galois_eq_lem_9188 (hq i).2.2 (hq i').2.2 h)
  have hcard : (Finset.univ.image q).card = d := by
    rw [Finset.card_image_of_injective _ fun i i' h => hinj i i' ⟨1, one_ne_zero, by rw [h, one_smul]⟩, Finset.card_univ,
      Fintype.card_fin]
  obtain ⟨L, a1, a2, a3⟩ := hpd
  have core_arithmetic_prop_of_abs_lem_6 : 0 < d := Module.finrank_pos.trans_le a2
  have hD := hK.nat_deg_exists_lem_2
  have h_diff_on_diff_hyp_6 : d ≤ d₀ := hd d (by
    have := hO _ (hV.abs_le_lem_6 ⊤ (Set.subset_univ _) c₀ j (linear_recurrence_le_lem θ c₀ p ∘ j) fun _ => trivial) (dim X (polynomial_rings_iff_lem_218 θ) (sp p))
      (b * (D * z * d) ^ b) (Finset.univ.image q) (Nat.succ_le_of_lt (by positivity))
      (Finset.forall_mem_image.2 fun i _ =>
        ⟨(hqV i).1.1 hpV, h_step_hyp_50234 i, h_eq_hyp_9468 d _ (hq i).2.1 (artin_galois_eq_lem_7224 (h_step_hyp_17474 i) (hq i).2.2)⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ h => congrArg q (hinj i i' h))
      (Finset.forall_mem_image.2 fun i _ h => hnj ((hqV i).2 h))
    rwa [hcard] at this)
  exact ⟨hpV, hnj, ⟨L, a1, a2.trans h_diff_on_diff_hyp_6, a3⟩, h_eq_hyp_9468 d₀ p hp ⟨L, a1, a2.trans h_diff_on_diff_hyp_6, a3⟩⟩

theorem mvpoly_poly_card_exists_lem_22 {W : Set A} (hW : Optimal X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W) (hw : dim X (polynomial_rings_iff_lem_218 θ) W = w) :
    (∀ c : Fin (w + 2) → κ, ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ PolynomialRingsNs232 K ((Fintype.card κ + 1) * (z * d₀) + 1) P ∧
      ∀ τ ∈ W, eval (θ τ ∘ c) P = 0) ∧
    ∃ p ∈ X, IsLeast {S | PolynomialRingsNs272 S ∧ W ⊆ S} (sp p) ∧ ∃ N ≤ b * (D * z * d₀) ^ b, CoreArithmeticNs2664 (sp p) N := by
  have hle := abs_le_lem_20 f hM hW.1
  obtain ⟨p, hp, rfl⟩ := polynomial_rings_exists_of_ideal_prime_lem_4 f hM hS hK hV hW
  have hac := core_arithmetic_prop_lem_2574 K
  have artin_galois_eq_lem_1764 : ∀ c₀, θ p c₀ ≠ 0 → ∃ j : Fin w → κ, AlgebraicIndependent K (linear_recurrence_le_lem θ c₀ p ∘ j) := fun c₀ hc =>
    (((((f.val_fld_3504 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (AlgClosureLoc6 K) hac p hp).2 c₀ hc).2 w).1 hw.ge).imp fun _ => artin_galois_iff_lem_350.1
  refine ⟨fun c => ?_, p, hp, ⟨⟨(hS.least p hp).1.1, ((f.val_fld_6206 A κ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ hM hS).2.1 (AlgClosureLoc6 K) hac p hp).1⟩,
    fun S h => (hS.least p hp).2 ⟨h.1, h.2 ⟨hp, fun _ _ h => h⟩⟩⟩, ?_⟩
  · have : ∃ (k : ℕ) (P : MvPolynomial (Fin (w + 2)) K), P ≠ 0 ∧ k ≤ (Fintype.card κ + 1) * (z * d₀) + 1 ∧
        P.IsHomogeneous k ∧ eval (θ p) (map (algebraMap K ℂ) (rename c P)) = 0 := by
      by_cases hc : θ p (c 0) = 0
      · exact ⟨1, MvPolynomial.X 0, X_ne_zero _, by omega, isHomogeneous_X _ _, by simpa using hc⟩
      obtain ⟨R, r1, r2, matrix_linear_le_lem_238⟩ := mvpoly_poly_tot_deg_ne_zero_lem_24 (A := K) (n := z * d₀) (linear_recurrence_le_lem θ (c 0) p) (artin_galois_eq_lem_1764 _ hc) (fun j hj a => by
        obtain ⟨L, a1, a2, a3⟩ := (core_arithmetic_nonempty_lem f hM hS hz hζ hK hV hb hX hO hd hp hW hw hc rfl hj).2.2.1
        exact artin_galois_prop_lem_1864 (artin_galois_prop_lem_374 hz hζ _ _ fun L' => ⟨fun x hx => L'.algebraMap_mem (algebraMap K _ ⟨x, hx⟩),
          fun i => L'.algebraMap_mem ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩⟩) ⟨L, a1, a2, Set.singleton_subset_iff.2 (a3 _ a)⟩)
        (c ∘ Fin.succ)
      obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := artin_galois_eq_lem_14 R r1
      refine ⟨_, P, p1, (r2.trans (Nat.mul_le_mul_right _ (by omega))).trans (Nat.le_succ _), p2, ?_⟩
      rw [← WittSubspaceNs26.schemes_curves_iff_of_mvpoly_poly_lem_4 (p2.rename_isHomogeneous.map _) hc, eval_map, ← aeval_def, aeval_rename, ← matrix_linear_le_lem_238, ← core_arithmetic_ne_zero_lem_70]
      congr 2
      funext i
      exact Fin.cases (div_self hc) (fun _ => rfl) i
    obtain ⟨k, P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := this
    refine ⟨map (algebraMap K ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap K ℂ).injective)).2 p1,
      ⟨⟨k, p2, core_arithmetic_ne_zero_lem_70.map _⟩, fun m => by rw [coeff_map]; exact (P.coeff m).2⟩, fun τ hτ => ?_⟩
    rw [← eval_rename, ← map_rename]
    exact hτ.2 _ ⟨k, _, core_arithmetic_ne_zero_lem_70.rename_isHomogeneous.map _, fun m => by rw [coeff_map]; exact artin_galois_le_lem_2678 (Subtype.prop _), rfl⟩ matrix_linear_le_lem_512
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (hM.ne p hp)
    obtain ⟨j, hj⟩ := artin_galois_eq_lem_1764 c₀ hc
    exact (core_arithmetic_nonempty_lem f hM hS hz hζ hK hV hb hX hO hd hp hW hw hc rfl hj).2.2.2

theorem card_le_lem_94 {n₀ : ℕ} (h₀ : 0 < d₀) (hn : ∀ a, a ^ n ≤ C ^ n * (b * (D * z * d₀) ^ b) → a ≤ n₀) (𝒮 : Finset (Set A))
    (h_mem_hyp_212 : ∀ W ∈ 𝒮, Optimal X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W) : 𝒮.card ≤ n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) := by
  classical
  have := hK.artin_galois_eq_lem_132
  have hD := hK.nat_deg_exists_lem_2
  have hac := core_arithmetic_prop_lem_2574 K
  have hKc : Countable (AlgClosureLoc6 K) := core_arithmetic_prop_lem_3812 K
  have h_mem_hyp_1702 : ζ ∈ AlgClosureLoc6 K := artin_galois_le_lem_2678 hζ
  have h_eq_hyp_1636 := (f.val_fld_6206 A κ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ hM hS).2.2
  choose tt h_ne_hyp_304 using (f.val_fld_3218 _ hKc).2
  have key : ∀ W : 𝒮, ∃ (v : Fin (Fintype.card κ + 1) × κ × Σ w : Fin (Fintype.card κ + 1), Fin w → κ) (p : A), p ∈ X ∧
      core_arithmetic_eq_lem_236 X θ (AlgClosureLoc6 K) p = W ∧ dim X (polynomial_rings_iff_lem_218 θ) (sp p) = v.1 ∧ p ∈ {τ ∈ V | ∀ i, θ τ (v.2.2.2 i) = tt v.2.2.1 i * θ τ v.2.1} ∧
      ¬ CoreArithmeticNs78 X θ sp {τ ∈ V | ∀ i, θ τ (v.2.2.2 i) = tt v.2.2.1 i * θ τ v.2.1} p ∧
      ∃ N ≤ b * (D * z * d₀) ^ b, CoreArithmeticNs2664 (sp p) N := fun ⟨W, hW⟩ => by
    have hW := h_mem_hyp_212 W hW
    obtain ⟨p, hp, e⟩ := polynomial_rings_exists_of_ideal_prime_lem_4 f hM hS hK hV hW
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (hM.ne p hp)
    obtain ⟨j, hj⟩ := ((((f.val_fld_3504 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (AlgClosureLoc6 K) hac p hp).2 c₀ hc).2 (dim X (polynomial_rings_iff_lem_218 θ) W)).1
      (by rw [e])
    obtain ⟨σ, h_eq_hyp_7896, h_abs_lt_hyp_28⟩ := (f.val_fld_6430 _ hKc).1 _ _ _ hj (h_ne_hyp_304 _)
    obtain ⟨p', hconj, -⟩ := hS.galois_mem_lem_4 σ (h_eq_hyp_7896 ζ h_mem_hyp_1702) p hp
    have e' := (((h_eq_hyp_1636 σ (h_eq_hyp_7896 ζ h_mem_hyp_1702)).2 p p' hconj).2 _ h_eq_hyp_7896).1.trans e
    obtain ⟨-, hp', a, ha, coreArithmeticDef_1500⟩ := hconj
    have hθ : ∀ c, θ p' c = a * σ (θ p c) := fun c => by simpa using congrFun coreArithmeticDef_1500 c
    have h1 := core_arithmetic_nonempty_lem f hM hS hz hζ hK hV hb hX hO hd hp' (e' ▸ hW) (by rw [e']) (c₀ := c₀)
      (by rw [hθ]; exact mul_ne_zero ha ((map_ne_zero σ).2 hc)) (j := j) (funext fun i => by
        rw [← h_abs_lt_hyp_28 i]
        simp only [Function.comp_apply, linear_recurrence_le_lem, hθ, map_div₀]
        exact mul_div_mul_left _ _ ha) (artin_galois_iff_lem_350.1 (h_ne_hyp_304 _))
    exact ⟨(⟨_, Nat.lt_succ_of_le (abs_le_lem_20 f hM (hS.sub _ (hS.least p' hp').1.1).1)⟩, c₀,
      ⟨⟨_, Nat.lt_succ_of_le (abs_le_lem_20 f hM hW.1)⟩, j⟩), p', hp', e', rfl, h1.1, h1.2.1, h1.2.2.2⟩
  choose v p linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372 core_arithmetic_le_of_matrix_zmod_lem using key
  have hinj : ∀ W W', ConvexMeasureNs1122 (θ (p W)) (θ (p W')) → W = W' := fun W W' h => Subtype.ext (by
    rw [← linear_recurrence_eq_lem_500, ← linear_recurrence_eq_lem_500]
    exact (((h_eq_hyp_1636 (RingEquiv.refl ℂ) rfl).2 _ _ ⟨linear_recurrence_eq_lem_486 W, linear_recurrence_eq_lem_486 W', h⟩).2 _ fun _ _ => rfl).1.symm)
  rw [← Fintype.card_coe]
  refine (Finset.card_le_mul_card_image_of_maps_to (f := v) (fun _ _ => Finset.mem_univ _) n₀ fun u _ => hn _ ?_).trans
    (Nat.mul_le_mul_left _ ?_)
  · rw [← Finset.card_image_of_injective (f := p) _ fun i i' h => hinj i i' ⟨1, one_ne_zero, by rw [h, one_smul]⟩]
    exact hO _ (hV.abs_le_lem_6 ⊤ (Set.subset_univ _) u.2.1 u.2.2.2 (tt u.2.2.1) fun _ => trivial) u.1 _ _
      (Nat.succ_le_of_lt (by positivity))
      (Finset.forall_mem_image.2 fun W hW => (Finset.mem_filter.1 hW).2 ▸ ⟨linear_recurrence_eq_lem_844 W, linear_recurrence_eq_lem_320 W, core_arithmetic_le_of_matrix_zmod_lem W⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ h => congrArg p (hinj i i' h))
      (Finset.forall_mem_image.2 fun W hW => (Finset.mem_filter.1 hW).2 ▸ linear_recurrence_eq_lem_372 W)
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_fun]
    generalize Fintype.card κ = m
    have : ∑ x : Fin (m + 1), m ^ (x : ℕ) ≤ (m + 1) * (m + 1) ^ m := by
      refine (Finset.sum_le_card_nsmul _ _ ((m + 1) ^ m) fun x _ => ?_).trans (by simp)
      exact (Nat.pow_le_pow_left (Nat.le_succ m) _).trans (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.lt_succ_iff.1 x.2))
    calc _ ≤ (m + 1) * ((m + 1) * ((m + 1) * (m + 1) ^ m)) := by gcongr; omega
      _ = _ := by ring

end CoreArithmeticNs1418.ArtinGaloisNs2422.K
