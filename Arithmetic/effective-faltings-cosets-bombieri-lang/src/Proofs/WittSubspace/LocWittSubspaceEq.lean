module
public import Proofs.CoreArithmetic.LocCoreArithmeticEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open Polynomial NumberField Arithmetic2.WittSubspaceWeightNs10.Core

theorem witt_subspace_eq_lem_3096 {γ ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → ℤ) (x : ι → S) :
    f.comp (mvpolyPolyDef_454 c x) = mvpolyPolyDef_454 c (f ∘ x) := by
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [mvpolyPolyDef_454]
  · rcases i with g | l <;> simp [mvpolyPolyDef_454]

private theorem artin_galois_eq_lem_4660 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (mvpolyPolyDef_454 c t) = mvpolyPolyDef_454 c (fun l => (t l : L)) := by
  rw [witt_subspace_eq_lem_3096]; congr 1

theorem witt_subspace_eq_of_mvpoly_poly_lem_210 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : algebraMap ℚ L (mvpolyPolyDef_454 c t P) = mvpolyPolyDef_454 c (fun l => (t l : L)) P := by
  rw [← RingHom.comp_apply, artin_galois_eq_lem_4660]

private theorem artin_galois_eq_of_mvpoly_poly_lem_292 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (mvpolyPolyDef_454 c t)).eval₂ (algebraMap ℚ L) x = zmodDef_250 c (fun l => (t l : L)) x P := by
  rw [eval₂_map, artin_galois_eq_lem_4660]; rfl

theorem witt_subspace_eq_of_mvpoly_poly_lem_334 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (D : MvPolynomial (γ ⊕ ι) ℤ) (x : L) :
    aeval x (P.map (mvpolyPolyDef_454 c t)) / ((mvpolyPolyDef_454 c t D : ℚ) : L) =
      zmodDef_250 c (fun l => (t l : L)) x P / mvpolyPolyDef_454 c (fun l => (t l : L)) D := by
  rw [aeval_def, artin_galois_eq_of_mvpoly_poly_lem_292, ← witt_subspace_eq_of_mvpoly_poly_lem_210, eq_ratCast]

private theorem mvpoly_poly_eq_lem_1574 {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ ArtinGaloisStruct252 ν ζ φ δ → ℚ) (ht : t' ∘ core_arithmetic_eq_lem_15082 = t) :
    (mvpolyPolyDef_454 c fun l => (t' l : L)).comp
        (MvPolynomial.rename (R := ℤ) (Sum.map id (core_arithmetic_eq_lem_15082 (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (mvpolyPolyDef_454 c t) := by
  subst ht
  rw [artin_galois_eq_lem_4660]
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [mvpolyPolyDef_454]
  · rcases i with g | l <;> simp [mvpolyPolyDef_454, core_arithmetic_eq_lem_15082]

theorem mvpoly_poly_prop_lem_86 {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ ArtinGaloisStruct252 ν ζ φ δ → ℚ) (ht : t' ∘ core_arithmetic_eq_lem_15082 = t) (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    (P.map (MvPolynomial.rename (R := ℤ) (Sum.map id (core_arithmetic_eq_lem_15082 (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom).map
      (mvpolyPolyDef_454 c fun l => (t' l : L)) = (P.map (mvpolyPolyDef_454 c t)).map (algebraMap ℚ L) := by
  rw [Polynomial.map_map, Polynomial.map_map, mvpoly_poly_eq_lem_1574 c t t' ht]

theorem mvpoly_poly_eq_lem_626 {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t' : σ ⊕ ArtinGaloisStruct252 ν ζ φ δ → ℚ) (f : Option φ) (v : IsArtinGaloisLtPred22 ζ δ) :
    mvpolyPolyDef_454 c (fun l => (t' l : L)) (MvPolynomial.X (Sum.inr (artinGaloisDef_450 f v))) = algebraMap ℚ L (t' (artinGaloisDef_450 f v)) := by
  rw [eq_ratCast]; simp [mvpolyPolyDef_454]

theorem sum_eq_of_coeff_deg_lem {B R : Type} [CommRing B] [CommRing R] (χ : B →+* R) (f : ℚ →+* R) {δ : ℕ}
    (u : Fin δ → B) (p : ℚ[X]) (hp : p.degree < δ) (hu : ∀ k, χ (u k) = f (p.coeff k)) :
    (∑ k : Fin δ, C (u k) * X ^ (k : ℕ)).map χ = p.map f := by
  ext n
  rw [coeff_map, coeff_map, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hn : n < δ
  · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext h.symm))
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, hu]
  · rw [Finset.sum_eq_zero fun (k : Fin δ) _ => ite_eq_right fun h : n = (k : ℕ) => hn (by rw [h]; exact k.2), map_zero,
      coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast not_lt.mp hn)), map_zero]

theorem witt_subspace_eq_lem_2504 {B B' R : Type} [CommRing B] [CommRing B'] [CommRing R] {χ : B →+* R}
    {χ' : B' →+* R} {p : B[X]} {p' : B'[X]} (hp : p.map χ = p'.map χ') (x : R) :
    p.eval₂ χ x = p'.eval₂ χ' x := by
  rw [← eval_map, hp, eval_map]

structure ArtinGaloisNs950.WittSubspaceStruct204 {B B' R η ζ : Type} [CommRing B] [CommRing B'] [CommRing R] (𝒞 : ArtinGaloisNs950 B η ζ)
    (χ : B →+* R) (𝒞' : ArtinGaloisNs950 B' η ζ) (χ' : B' →+* R) : Prop where
  D : χ 𝒞.D = χ' 𝒞'.D
  vp : χ 𝒞.vp = χ' 𝒞'.vp
  β : χ 𝒞.β = χ' 𝒞'.β
  W : 𝒞.W.map χ = 𝒞'.W.map χ'
  be : 𝒞.be.map χ = 𝒞'.be.map χ'
  e : 𝒞.e.map χ = 𝒞'.e.map χ'
  y : ∀ j, (𝒞.y j).map χ = (𝒞'.y j).map χ'
  mvpolyPolyDef_720 : ∀ i, (𝒞.mvpolyPolyDef_720 i).map χ = (𝒞'.mvpolyPolyDef_720 i).map χ'
  witt_subspace_eq_lem_2366 : ∀ i, (𝒞.witt_subspace_eq_lem_2366 i).map χ = (𝒞'.witt_subspace_eq_lem_2366 i).map χ'
  submoduleDef_176 : ∀ i, (𝒞.submoduleDef_176 i).map χ = (𝒞'.submoduleDef_176 i).map χ'
  θ : ∀ i, (𝒞.θ i).map χ = (𝒞'.θ i).map χ'
  e' : ∀ i, (𝒞.e' i).map χ = (𝒞'.e' i).map χ'

section
variable {B B' R η ζ A : Type} {E : ζ → Type} [CommRing B] [CommRing B'] [CommRing R] [Fintype A]
  [∀ i, Fintype (E i)] {𝒞 : ArtinGaloisNs950 B η ζ} {χ : B →+* R} {𝒞' : ArtinGaloisNs950 B' η ζ} {χ' : B' →+* R}

def ArtinGaloisNs950.ConvexMeasureNs1308.wittSubspaceDef_458 (h : 𝒞.WittSubspaceStruct204 χ 𝒞' χ') (S : 𝒞'.ConvexMeasureNs1308 χ' A E) : 𝒞.ConvexMeasureNs1308 χ A E where
  Θ := S.Θ
  ρ := S.ρ
  s := S.s
  inj := S.inj
  prod_mem_of_submodule_lem_12 := ⟨by rw [h.W]; exact S.prod_mem_of_submodule_lem_12.1, fun i => by rw [h.witt_subspace_eq_lem_2366 i]; exact S.prod_mem_of_submodule_lem_12.2 i⟩
  mvpolyPolyDef_720 i a := (witt_subspace_eq_lem_2504 (h.mvpolyPolyDef_720 i) _).trans (S.mvpolyPolyDef_720 i a)

theorem ArtinGaloisNs950.ConvexMeasureNs1308.witt_subspace_prop_lem_62 (h : 𝒞.WittSubspaceStruct204 χ 𝒞' χ') (S : 𝒞'.ConvexMeasureNs1308 χ' A E) {k₂ : ℕ}
    (hS : S.GeneralPosition k₂) : (S.wittSubspaceDef_458 h).GeneralPosition k₂ := by
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := hS
  refine ⟨by rw [h.D]; exact h1, by rw [h.vp]; exact h2, by rw [h.β]; exact h3,
    fun i x y hxy => h4 i ?_, fun i σ => ?_, ?_⟩
  · simp only [witt_subspace_eq_lem_2504 (h.θ i)] at hxy; exact hxy
  · rw [witt_subspace_eq_lem_2504 (h.e' i)]; exact h5 i σ
  · simp only [witt_subspace_eq_lem_2504 h.e]; exact core_arithmetic_eq_lem_23628

theorem ArtinGaloisNs950.ConvexMeasureNs1308.witt_subspace_prop_lem_504 (h : 𝒞.WittSubspaceStruct204 χ 𝒞' χ') (S : 𝒞'.ConvexMeasureNs1308 χ' A E) {T : AbelianHeightsNs136 R η ζ A E}
    (hT : (S.wittSubspaceDef_458 h).MatrixLinearNs364 T) : S.MatrixLinearNs364 T := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT
  refine ⟨h1, h2.trans h.vp, h3.trans h.β, fun i σ => ⟨?_, ?_, ?_⟩, fun a => ⟨?_, ?_, fun j => ?_⟩⟩
  · exact (h4 i σ).1.trans (witt_subspace_eq_lem_2504 (h.θ i) _)
  · exact (h4 i σ).2.1.trans (witt_subspace_eq_lem_2504 (h.e' i) _)
  · rw [← h.D]; exact (h4 i σ).2.2.trans (witt_subspace_eq_lem_2504 (h.submoduleDef_176 i) _)
  · exact (h5 a).1.trans (witt_subspace_eq_lem_2504 h.e _)
  · rw [← h.D]; exact (h5 a).2.1.trans (witt_subspace_eq_lem_2504 h.be _)
  · rw [← h.D]; exact ((h5 a).2.2 j).trans (witt_subspace_eq_lem_2504 (h.y j) _)
end

def coeffAbsDef_8 {ζ : Type} (δ : ℕ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : IsArtinGaloisLtPred22 ζ δ → ℚ
  | .inl (i, j, k) => (![θ i, e' i] j).coeff k
  | .inr (.inl k) => e.coeff k
  | .inr (.inr j) => ![vp, β] j

theorem core_arithmetic_eq_lem_15708 : IsCoreArithmeticEqPred1466 := by
  intro h_step_hyp_62958 h_step_hyp_2416 h_step_hyp_50042 h_step_hyp_28806 γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N g D' b hk₂ h_step_hyp_21358
  obtain ⟨coreArithmeticDef_1410, hS⟩ := h_step_hyp_62958 γ σ ν η ζ φ 𝒜 δ k g
  obtain ⟨cN, hN⟩ := h_step_hyp_2416 δ k₁ k₂ hk₂
  refine ⟨cN * (1 + coreArithmeticDef_1410 + k), fun J c t L _ _ _ ϑ Ps w matrix_linear_exists_lem_288 h_sum_hyp_22 hPs => ?_⟩
  obtain ⟨A, E, _, _, _, S, a₀, V, hΘ, hA, hE, hV0, h_mem_hyp_1362, hfin, -⟩ := hS J c t L ϑ matrix_linear_exists_lem_288
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → CoreArithmeticInjNs2 L, ∀ p : Nat.Primes, w' p = w p :=
    ⟨fun n => if h : n.Prime then w ⟨n, h⟩ else w ⟨2, Nat.prime_two⟩, fun p => dite_eq_left p.2⟩
  have hx : ∀ i, S.ρ i (S.s i a₀) = 𝒜.convexMeasureDef_152 c t ϑ g i := fun i => by
    rw [← S.mvpolyPolyDef_720 i a₀, hΘ]; exact artin_galois_eq_of_mvpoly_poly_lem_292 c t (𝒜.mvpolyPolyDef_720 g i) ϑ
  obtain ⟨θ, e', e, vp, β, h_step_hyp_57186, h_step_hyp_20206, hq⟩ := hN L η ζ A E (artinGaloisDef_318 𝒜 g c t) S a₀ (𝒜.schemes_curves_eq_lem_2522 g)
    (Ps.image fun p : Nat.Primes => (p : ℕ)) w' (fun q => padicValNat q V) matrix_linear_exists_lem_288.field.1 hA hE
    matrix_linear_exists_lem_288.conjecture_proved_entry.2.1 (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨h_step_hyp_27448, hyv, witt_subspace_prop_lem_538, h_step_hyp_41694⟩ := hPs p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfin (w p) p h_step_hyp_27448
      rw [hw' p]
      refine ⟨h_step_hyp_27448, h1, h2, h3, h4, fun j => ?_, fun i => ?_, h5, fun hc => ⟨(h_step_hyp_41694 hc).1, fun i => ?_⟩⟩
      · show (w p).valuation L (aeval (S.Θ a₀) ((𝒜.y g j).map (mvpolyPolyDef_454 c t)) / ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L)) ≤
          (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hΘ, witt_subspace_eq_of_mvpoly_poly_lem_334, zpow_zero, map_one]; exact hyv j
      · show (w p).valuation L (aeval (S.ρ i (S.s i a₀)) ((𝒜.submoduleDef_176 g i).map (mvpolyPolyDef_454 c t)) /
          ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L)) ≤ (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hx i, witt_subspace_eq_of_mvpoly_poly_lem_334, zpow_zero, map_one]; exact witt_subspace_prop_lem_538 i
      · rw [hx i]; exact (h_step_hyp_41694 hc).2 i)
  have hH : (cN : ℝ) * (1 + ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)),
      ((padicValNat q V : ℝ) + 1) * Real.log q) ≤ ((cN * (1 + coreArithmeticDef_1410 + k) : ℕ) : ℝ) * J := by
    have h_finrank_le_hyp_28 := h_step_hyp_50042 V (Ps.image fun p : Nat.Primes => (p : ℕ)) hV0 fun q hq => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq; exact p.2
    have hsum : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q ≤ k * J := by
      rw [Finset.sum_image (g := fun p : Nat.Primes => (p : ℕ)) fun a _ b _ h => Subtype.ext h]; exact h_sum_hyp_22
    rw [← sub_nonneg]
    have matrix_eq_zero_lem_168 := matrix_linear_exists_lem_288.size.1
    have h_le_hyp_2026 : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
    have hsplit : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), ((padicValNat q V : ℝ) + 1) * Real.log q =
        ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), (padicValNat q V : ℝ) * Real.log q +
          ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (h_finrank_le_hyp_28.trans h_mem_hyp_1362) hsum) h_le_hyp_2026,
      mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 h_le_hyp_2026]
  refine ⟨coeffAbsDef_8 δ θ e' e vp β, fun v => ?_,
    fun h0 => h_step_hyp_20206.2.2.1 (by show algebraMap ℚ L β = 0; rw [show β = 0 from h0, map_zero]),
    fun p hp => ?_, fun t' ht hY => ?_⟩
  · rcases v with ⟨i, j, k⟩ | k | j
    · fin_cases j
      · exact ((h_step_hyp_57186.1 (θ i) (by simp)).2 k).trans hH
      · exact ((h_step_hyp_57186.1 (e' i) (by simp)).2 k).trans hH
    · exact ((h_step_hyp_57186.1 e (by simp)).2 k).trans hH
    · fin_cases j
      · exact h_step_hyp_57186.2.1.trans hH
      · exact h_step_hyp_57186.2.2.trans hH
  · have hbv : aeval (S.Θ a₀) ((𝒜.be g).map (mvpolyPolyDef_454 c t)) / ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L) = 𝒜.wittSubspaceDef_30 c t ϑ g := by
      rw [hΘ]; exact witt_subspace_eq_of_mvpoly_poly_lem_334 c t (𝒜.be g) 𝒜.D ϑ
    have h_mem_hyp_1504 := (hq p (Finset.mem_image_of_mem _ hp)).2
    rw [hw' p] at h_mem_hyp_1504
    rw [← hbv]; exact h_mem_hyp_1504
  · have IsPolyCoeffNatDegLePred6 : ∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ := fun a ha => (h_step_hyp_57186.1 a ha).1
    have hSI : (mvpolyPolyDef_878 𝒜 δ (some g)).WittSubspaceStruct204 (mvpolyPolyDef_454 c fun l => (t' l : L))
        ((artinGaloisDef_318 𝒜 g c t).artinGaloisDef_14 θ e' e vp β) (algebraMap ℚ L) :=
      { D := RingHom.congr_fun (mvpoly_poly_eq_lem_1574 c t t' ht) 𝒜.D
        vp := (mvpoly_poly_eq_lem_626 c t' (some g) (.inr (.inr 0))).trans (by rw [hY]; rfl)
        β := (mvpoly_poly_eq_lem_626 c t' (some g) (.inr (.inr 1))).trans (by rw [hY]; rfl)
        W := mvpoly_poly_prop_lem_86 c t t' ht 𝒜.W
        be := mvpoly_poly_prop_lem_86 c t t' ht (𝒜.be g)
        e := sum_eq_of_coeff_deg_lem _ _ (fun k => MvPolynomial.X (Sum.inr (artinGaloisDef_450 (σ := σ) (some g) (.inr (.inl k)))))
          e (IsPolyCoeffNatDegLePred6 e (by simp)) fun k => (mvpoly_poly_eq_lem_626 c t' (some g) (.inr (.inl k))).trans (by rw [hY]; rfl)
        y := fun j => mvpoly_poly_prop_lem_86 c t t' ht (𝒜.y g j)
        mvpolyPolyDef_720 := fun i => mvpoly_poly_prop_lem_86 c t t' ht (𝒜.mvpolyPolyDef_720 g i)
        witt_subspace_eq_lem_2366 := fun i => mvpoly_poly_prop_lem_86 c t t' ht (𝒜.witt_subspace_eq_lem_2366 g i)
        submoduleDef_176 := fun i => mvpoly_poly_prop_lem_86 c t t' ht (𝒜.submoduleDef_176 g i)
        θ := fun i => sum_eq_of_coeff_deg_lem _ _
          (fun k => MvPolynomial.X (Sum.inr (artinGaloisDef_450 (σ := σ) (some g) (.inl (i, 0, k))))) (θ i) (IsPolyCoeffNatDegLePred6 _ (by simp))
          fun k => (mvpoly_poly_eq_lem_626 c t' (some g) (.inl (i, 0, k))).trans (by rw [hY]; rfl)
        e' := fun i => sum_eq_of_coeff_deg_lem _ _
          (fun k => MvPolynomial.X (Sum.inr (artinGaloisDef_450 (σ := σ) (some g) (.inl (i, 1, k))))) (e' i) (IsPolyCoeffNatDegLePred6 _ (by simp))
          fun k => (mvpoly_poly_eq_lem_626 c t' (some g) (.inl (i, 1, k))).trans (by rw [hY]; rfl) }
    obtain ⟨-, hC⟩ := h_step_hyp_21358 L (mvpolyPolyDef_454 c fun l => (t' l : L))
    obtain ⟨hgen, hunit⟩ := hC A E ((S.artinGaloisDef_14 θ e' e vp β).wittSubspaceDef_458 hSI)
    have h_eq_hyp_8262 := hgen (ArtinGaloisNs950.ConvexMeasureNs1308.witt_subspace_prop_lem_62 hSI _ h_step_hyp_20206)
    have hχ : ∀ P, mvpolyPolyDef_454 c (fun l => (t' l : L)) P = ((mvpolyPolyDef_454 c t' P : ℚ) : L) := fun P => by
      rw [← witt_subspace_eq_of_mvpoly_poly_lem_210, eq_ratCast]
    have h_step_hyp_608 : mvpolyPolyDef_454 c t' D' ≠ 0 := fun h => h_eq_hyp_8262 (by rw [hχ, h, Rat.cast_zero])
    obtain ⟨T, r, h_step_hyp_23190, h_step_hyp_2238, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.mpr h_eq_hyp_8262)
    refine ⟨h_step_hyp_608, fun p hp a => ?_⟩
    have h_step_hyp_26470 := (hq p (Finset.mem_image_of_mem _ hp)).1 T (ArtinGaloisNs950.ConvexMeasureNs1308.witt_subspace_prop_lem_504 hSI _ h_step_hyp_23190) h_step_hyp_2238 (r a)
      (by rw [← hrange]; exact Set.mem_range_self a)
    rw [hw' p] at h_step_hyp_26470
    have hra : r a = ((mvpolyPolyDef_454 c t' (b a) / mvpolyPolyDef_454 c t' D' ^ N : ℚ) : L) := by
      have h1 := hr a
      rw [hχ, hχ] at h1
      rw [Rat.cast_div, Rat.cast_pow, eq_div_iff (pow_ne_zero _ (by exact_mod_cast h_step_hyp_608)), mul_comm]
      exact h1
    rw [hra] at h_step_hyp_26470
    by_cases hx0 : mvpolyPolyDef_454 c t' (b a) / mvpolyPolyDef_454 c t' D' ^ N = 0
    · simp [hx0]
    · exact (h_step_hyp_28806 L (w p) p 0 _ (hPs p hp).1 hx0).mp h_step_hyp_26470

end Arithmetic2.WittSubspaceWeightNs10.Loc
