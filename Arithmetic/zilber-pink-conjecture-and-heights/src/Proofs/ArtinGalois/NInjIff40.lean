import Proofs.SchemesCurves.NDen
import Proofs.ArtinGalois.CTensorLiouvilleNs18

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048.PolynomialRingsNs1828.N
open Set Function PureShimura.MatrixLinearNs2048.P PureShimura.PolynomialRingsNs2190 NumberField Filter Topology Matrix
open MvPolynomial (aeval X eval₂ eval₂Hom)
open ArtinGaloisNs1350 (AlgebraicNumbers CombinatoricsGraphNs618 ArtinGaloisNs300 Is)
open PolynomialRingsNs526 (ArtinGaloisNs530 MatrixLinearNs2828 SchemesCurvesNs588)
open PureShimuraBounds PureShimuraBounds.C

section
variable {A B τ : Type} [CommRing A] [CommRing B] {R : ℕ}
theorem inj_iff_lem_40 {S : Subring B} (κ' : A →+* S) (t' : τ → S) {κ : A →+* B} {t : τ → B} (h1 : ∀ a, (κ' a).1 = κ a)
    (h2 : ∀ b, (t' b).1 = t b) : Injective (eval₂Hom κ' t') ↔ Injective (eval₂Hom κ t) := by
  rw [show eval₂Hom κ t = S.subtype.comp (eval₂Hom κ' t') from MvPolynomial.ringHom_ext (by simp [h1]) (by simp [h2])]
  exact (Injective.of_comp_iff Subtype.val_injective _).symm
theorem matrix_linear_exists_lem_154 (f : A →+* B) (i : Injective f) {ρ : τ → A} {a : A} (h : MatrixLinearNs2678 R (f ∘ ρ) (f a)) : MatrixLinearNs2678 R ρ a :=
  h.imp fun P p => ⟨p.1, i (p.2.trans (AlgHom.congr_fun (MvPolynomial.comp_aeval ρ f.toIntAlgHom) P).symm)⟩
theorem core_arithmetic_mem_lem_864 {ρ : τ → A} {a : A} (h : MatrixLinearNs2678 R ρ a) : a ∈ Subring.closure (range ρ) := by
  obtain ⟨P, -, rfl⟩ := h
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => pow_mem (Subring.subset_closure (mem_range_self i)) _)
theorem mvpoly_poly_mem_lem_44 (f : A →+* B) (i : Injective f) {ρ : τ → A} {a : A} (h : f a ∈ Subring.closure (range (f ∘ ρ))) :
    a ∈ Subring.closure (range ρ) := by
  rw [range_comp, ← RingHom.map_closure] at h
  obtain ⟨a', p, e⟩ := h
  exact i e ▸ p
end
variable {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {s : CoreArithmeticNs3762.WittSubspaceNs8} {l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l}
  {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {E₀ : Matrix (Fin s.N) (Fin D.n) ℂ}
theorem matrix_linear_mem_lem_2426 {O : Subring AlgebraicNumbers} {R : ℕ} (h : ∀ z, PolynomialRingsNs410 R z → z ∈ O) {f : T.R} (p : M.IsMultiplicativeSpectrumPoint m R f) : f ∈ Algebra.adjoin O (range m.z) := by
  obtain ⟨P, p, rfl⟩ := p
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun e _ => mul_mem (Subalgebra.algebraMap_mem _ (⟨_, h _ (p.2 e)⟩ : O)) (prod_mem fun i _ => pow_mem (matrixMatrixDef_208 i) _)
theorem artin_galois_exists_lem_356 (pt : IsPolynomialRingsExistsPred100) (a : CoreArithmeticNs228 o m H 𝒬 E₀) (u0 : a.u ≠ 0) (e : a.A →+* ℂ) : ∃ g, MatrixLinearNs62 a.P 𝒬 e g := by
  obtain ⟨σ, x, h⟩ := ((pt T m _).1 a.toSchemesCurvesNs4).2.2 u0 e
  obtain ⟨g, p⟩ := (a.fr x _ h).1
  have := core_arithmetic_exists_lem_2 p σ.symm.toRingHom
  rw [show σ.symm.toRingHom.comp (σ.toRingHom.comp e) = e from RingHom.ext fun _ => σ.symm_apply_apply _] at this
  exact ⟨_, this⟩

theorem matrix_linear_prop_of_matrix_lem (pt : IsPolynomialRingsExistsPred100) {C₀ C : D.LinearRecurrenceNs6} (h_step_hyp_14376 : Is o 1 C₀ 3 m) {ε : m.κ ≃ Fin (C.r 3)} (is : Is o 1 C 3 m)
    (li : PolynomialRingsNs1196.PolynomialRingsChainNs4 C o m ε) {r : ℕ} (a : Fin r → CoreArithmeticNs228 o m H 𝒬 E₀) (u0 : ∀ i, (a i).u ≠ 0) (hk : ∀ i j, ArtinGaloisNs3002 (a i) (a j)) {K : PolynomialRingsNs526.CoreArithmeticNs2402}
    (artinGaloisDef_710 : FiniteDimensional ℚ K) (j : K →+* AlgebraicNumbers) (hj : ∀ a, (j a).1 = a) (h_norm_le_hyp_170 : C.ζ 3 ∈ K) {ξ : 𝓞 K} {d₀ N₀ N' R₀ : ℕ}
    {ϑ : Fin 2 → AlgebraicNumbers} (d0 : 0 < d₀) (n0 : 0 < N₀) (v1 : d₀ ∣ N₀) (v2 : 2 ∣ N₀) (v3 : (matrix_linear_mem_lem_2370 s.L ℤ).det.natAbs ∣ N₀) (matrix_linear_le_lem_1238 : N' ∣ N₀)
    (t0 : ϑ 0 = j ξ) (t1 : ϑ 1 = (d₀ : AlgebraicNumbers)⁻¹) (cs : ∀ i, ↑(a i).cs = range ϑ) {O : Subring AlgebraicNumbers} (hO : O = .closure (range ϑ))
    (mvpolyPolySuppDef_90 : ∀ b : 𝓞 K, j b ∈ O) (polynomial_rings_iff_lem_290 : ∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ i, b i ∈ Algebra.adjoin O (range m.z)) ∧
      m.prod_eq_lem_2 c ^ k = ∑ i, b i * (a i).u) (ρ : ∀ i, Fin 2 ⊕ Option m.κ → (a i).A)
    (r1 : ∀ i, T.φ (ρ i (.inl 0)) = T.ι (algebraMap AlgebraicNumbers T.R (ϑ 0)))
    (r2 : ∀ i l, T.φ (ρ i (.inr (some l))) = T.ι (m.z l) / T.ι (m.z ((a i).I 0))) (h_step_hyp_3140 : T.k ≤ R₀) (h_step_hyp_36478 : CoreArithmeticNs3620 R₀ ξ)
    (IsDerivExistsPred14 : ∀ i, IsJacobsonRing (a i).A)
    (st : ∀ i (N : ℕ), 0 < N → MatrixLinearNs2828 (algebraMap (a i).A (Localization.Away (N : (a i).A)) ∘ (a i).P.t) →
      (∀ e : (a i).A →+* ℂ, ∃ g, MatrixLinearNs62 (a i).P 𝒬 e g) → MatrixLinearNs2828 (algebraMap (a i).A (Localization.Away (N' : (a i).A)) ∘ (a i).P.t) ∧
        IsMvpolyPolyPrimeExistsPred80 N₀ (a i).P 𝒬 ∧ IsIdealPrimeMvpolyExistsPred N₀ R₀ (ρ i) (a i).P 𝒬) :
    ∃ (W : ArtinGaloisNs530 D C s K) (ψ : W.F ≃+* T.F), IsSchemesCurvesExistsPred50 R₀ W ∧ PolynomialRingsNs526.CoreArithmeticNs1994 o m ε W ψ ∧ ∀ G : W.SchemesCurvesNs726 H N₀ → W.SchemesCurvesNs726 H N₀, SchemesCurvesNs588 (G · |>.fin) ∧
      SchemesCurvesNs588 (G · |>.gen) ∧ SchemesCurvesNs588 (G · |>.polynomial_rings_iff_lem_290) ∧ SchemesCurvesNs588 (G · |>.measurableDef_2) ∧ SchemesCurvesNs588 (G · |>.mvpoly_poly_iff_of_prime_lem) ∧ SchemesCurvesNs588 (G · |>.fr) ∧ SchemesCurvesNs588 (G · |>.abs_ne_zero_of_mvpoly_poly_lem_22) ∧ SchemesCurvesNs588 (G · |>.hk) := by
  classical
  have va := core_arithmetic_eq_lem_16654
  choose δ hδ using fun i => polynomialRingsDef_188 (m.matrix_linear_mem_lem_1776 i)
  obtain ⟨c1, c2⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_412 O is li
  have h_mem_hyp_3274 : ∀ i, ∀ c ∈ (a i).cs, c ∈ O := fun i c p => hO.ge (Subring.subset_closure ((cs i).le p))
  have matrix_linear_le_lem_562 := fun j => (core_arithmetic_mem_lem_318 (a j).toSchemesCurvesNs4 (h_mem_hyp_3274 j)).1
  have U : ∀ j, ∃ A ∈ C.𝒯 3, ∃ (k d : ℕ) (Q : MvPolynomial (Fin (C.r 3)) AlgebraicNumbers), (∀ e, Q.coeff e ∈ O) ∧ Q.IsHomogeneous d ∧
      aeval (m.z ∘ ε.symm) ((X (ε ((a j).I 0)) * ∏ l ∈ A, X l) * Q) = (a j).u ^ (k + 1) := fun j => by
    obtain ⟨c, p, d1, d2, -⟩ := (core_arithmetic_mem_lem_318 (a j).toSchemesCurvesNs4 (h_mem_hyp_3274 j)).2
    obtain ⟨A, q, h⟩ := c1 c p
    obtain ⟨k, u, u1, core_arithmetic_eq_lem_20322⟩ := d1
    obtain ⟨k', u', wittMvpolyPolyDef_84, u4⟩ := CoreArithmeticNs1746.sum_prod_mem_of_mvpoly_poly_lem fun l p => (h l p).trans d2
    obtain ⟨k, d, Q, p', p, e⟩ := mvpoly_poly_coeff_exists_lem_2 ε (f := m.z ((a j).I 0) * ∏ l ∈ A, m.z (ε.symm l)) (j := 1 + A.card) (CombinatoricsGraphNs618.zmod_eq_lem_358 (m.matrix_linear_mem_lem_1776 _)
      fun t x => by simp [fun i => linear_recurrence_iff_lem_20.1 (m.matrix_linear_mem_lem_1776 i) t x, Finset.prod_mul_distrib]) (a j).hu.1 (matrix_linear_le_lem_562 j)
      ⟨k + k', _, mul_mem u1 wittMvpolyPolyDef_84, by rw [pow_add, core_arithmetic_eq_lem_20322, u4, mul_mul_mul_comm]⟩
    exact ⟨A, q, k, d, Q, p', p, by simpa using e⟩
  choose A hA k d Q IsZmodLePred10 hQ coreArithmeticDef_482 using U
  have V : ∀ q : Finset (Fin (C.r 3)) × Fin (C.r 3), ∃ (M : ℕ) (b : Fin r → MvPolynomial (Fin (C.r 3)) AlgebraicNumbers), (∀ j e, (b j).coeff e ∈ O) ∧ (q.1 ∈ C.𝒯 3 →
      (∏ l ∈ insert q.2 q.1, m.z (ε.symm l)) ^ M = ∑ j, aeval (m.z ∘ ε.symm) (b j) * (a j).u ^ (k j + 1)) := fun q => by
    by_cases h : q.1 ∈ C.𝒯 3
    · obtain ⟨c, p, v⟩ := c2 _ h q.2
      obtain ⟨_, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := polynomial_rings_iff_lem_290 c p
      exact (mvpoly_poly_exists_of_sum_lem ε matrix_linear_le_lem_562 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 (prod_mem fun _ _ => matrixMatrixDef_208 _) v fun j => k j + 1).imp fun _ h => h.imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, 0, fun _ _ => zero_mem O, (absurd · h)⟩
  choose M b IsCoreArithmeticLtPred24 hb using V
  have : NumberField K := ⟨⟩
  obtain ⟨g, γ, hγ⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 K)
  let κ := j.comp (algebraMap (𝓞 K) K)
  have h_exists_hyp_390 : ∀ N, d₀ ∣ N → ∀ c ∈ range ϑ, ∃ b, κ b = N * c := by
    rintro _ ⟨N, rfl⟩
    exact forall_mem_range.2 (Fin.forall_fin_two.2 ⟨⟨(d₀ * N : ℕ) * ξ, by rw [map_mul, map_natCast, t0]; rfl⟩, N, by
      rw [map_natCast, t1, Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 d0.ne'), one_mul]⟩)
  have polynomial_rings_eq_lem_3886 := fun i N MatrixLinearNs996 (v : d₀ ∣ N) => ring1 (a i).toSchemesCurvesNs4 (hδ _) κ hγ MatrixLinearNs996 (fun q p => h_exists_hyp_390 N v q ((cs i).le p)) rfl
  have hw : ∀ i l, convexMeasureDef_860 (a i).toSchemesCurvesNs4 (δ ((a i).I 0)) (κ ∘ γ) l ∈ (a i).A := fun i => by
    have t := Subring.closure_le.1 (artin_galois_eq_lem_1032 (a i).toSchemesCurvesNs4 (hδ _)).ge
    rintro (l | _ | l)
    exacts [(Subring.closure_le (t := (a i).A.comap (algebraMap AlgebraicNumbers T.F))).2 (fun c p => t (.inr (.inl ⟨c, (cs i).ge p, rfl⟩)))
      (hO.le (mvpolyPolySuppDef_90 (γ l))), t (.inl rfl), t (.inr (.inr ⟨l, rfl⟩))]
  have matrix_linear_iff_lem_906 := fun i N MatrixLinearNs996 (v : d₀ ∣ N) => matrixLinearDef_4 MatrixLinearNs996 (polynomial_rings_eq_lem_3886 i N MatrixLinearNs996 v).2.1 (hw i)
  have ch := fun i => (((va T).2.2 m _).2 (a i).toMatrixLinearNs1998).1
  have convex_measure_prop_lem_1812 := fun i => (a i).ok.2.1
  have hx := fun i e => And.intro ((polynomial_rings_eq_lem_3886 i d₀ d0 dvd_rfl).2.1 ((convex_measure_prop_lem_1812 i e).1 ▸ ((a i).P.t e).2)) ((polynomial_rings_eq_lem_3886 i d₀ d0 dvd_rfl).2.2.2.1 e)
  have kl : ∀ i (d : Derivation ℤ T.F T.F) f, (∀ b, d ((a i).t b) = 0) → d f = 0 := fun i d f h => by simp [ch i d f, h]
  choose d₁ d1 e1 using fun i => artin_galois_exists_of_inj_lem (Int.castRingHom ℚ) Int.cast_injective (fun q => ⟨q.den, q.num, q.den_ne_zero, by simp⟩)
    _ _ _ (hx i) (fun e c => by rw [eq_ratCast, ← map_ratCast (algebraMap AlgebraicNumbers T.F), linear_recurrence_eq_zero_lem_6]) (fun b c => ((a i).ht c).2 b) (kl i)
  let := ((algebraMap AlgebraicNumbers T.F).comp j).toAlgebra
  choose d₂ d2 e2 using fun i => artin_galois_exists_of_inj_lem (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective (artin_galois_exists_lem_1022 K)
    _ _ _ (hx i) (fun e c => linear_recurrence_eq_zero_lem_6 (algebraMap AlgebraicNumbers T.F) ((a i).d e) (j c)) (fun b c => ((a i).ht c).2 b) (kl i)
  have polynomial_rings_eq_lem_3548 : ∀ i, Injective (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers T.F).comp κ) (a i).t) := fun i =>
    have p := polynomial_rings_eq_lem_3886 i _ (mul_pos d0 (d2 i)) (dvd_mul_right _ _)
    (inj_iff_lem_40 (((algebraMap AlgebraicNumbers T.F).comp κ).codRestrict _ p.1) (Subring.inclusion p.2.1 ∘ (a i).P.t) (fun _ => rfl)
      fun e => (convex_measure_prop_lem_1812 i e).1).1 (inj_eq_lem_482 (e2 i _ (mul_pos d0 (d2 i)) (dvd_mul_left _ _) _ _ (fun _ => rfl) fun e => (convex_measure_prop_lem_1812 i e).1))
  replace st := fun i => st i _ (mul_pos d0 (d1 i)) (by
      let := (Subring.inclusion (polynomial_rings_eq_lem_3886 i _ (mul_pos d0 (d1 i)) (dvd_mul_right _ _)).2.1).toAlgebra
      have := matrix_linear_iff_lem_906 i _ (mul_pos d0 (d1 i)) (dvd_mul_right _ _)
      exact schemes_curves_prop_lem_156 (B := MatrixLinearNs1282 (convexMeasureDef_860 (a i).toSchemesCurvesNs4 (δ ((a i).I 0)) (κ ∘ γ)) (d₀ * d₁ i)) (dvd_refl (d₀ * d₁ i))
        (e1 i _ (mul_pos d0 (d1 i)) (dvd_mul_left _ _) _ _ (fun z => (map_intCast (Subring.subtype (MatrixLinearNs1282 (convexMeasureDef_860 (a i).toSchemesCurvesNs4
          (δ ((a i).I 0)) (κ ∘ γ)) (d₀ * d₁ i))) z).trans
          (map_intCast (algebraMap ℚ T.F) z).symm) fun e => (convex_measure_prop_lem_1812 i e).1)) (artin_galois_exists_lem_356 pt (a i) (u0 i))
  clear e1 e2
  have det_le_lem_16 : ∀ (S : Type) [CommRing S], (matrix_linear_mem_lem_2370 s.L S).det = ((matrix_linear_mem_lem_2370 s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (matrix_linear_mem_lem_2370 s.L ℤ)).symm
  obtain ⟨a₀, hE⟩ := schemes_curves_exists_lem_28 κ (h_exists_hyp_390 N₀ v1) (E := ⋃ i, ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs)) (Set.toFinite _) (by
    have : ∀ P : MvPolynomial (Fin (C.r 3)) AlgebraicNumbers, (∀ e, P.coeff e ∈ O) → (P.coeffs : Set AlgebraicNumbers) ⊆ Subring.closure (range ϑ) :=
      fun P h z p => by obtain ⟨e, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p; exact hO.le (h e)
    exact iUnion_subset fun i => union_subset (this _ (IsZmodLePred10 i)) (iUnion_subset fun q => this _ (IsCoreArithmeticLtPred24 q i)))
  obtain ⟨N₂, hN⟩ : ∃ N₂, N₂ = N₀ ^ (a₀ + 1) := ⟨_, rfl⟩
  rw [← hN] at hE
  have mvpoly_poly_le_of_submodule_lem : ∀ (P : MvPolynomial (Fin (C.r 3)) AlgebraicNumbers) i, ↑P.coeffs ⊆ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs : Set AlgebraicNumbers) →
      ∃ P', MvPolynomial.map κ P' = .C (N₂ : AlgebraicNumbers) * P := fun P i h => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => by
    obtain ⟨e, q, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at q
    rw [MvPolynomial.coeff_C_mul]
    exact hE _ (mem_iUnion.2 ⟨i, h (MvPolynomial.coeff_mem_coeffs e (right_ne_zero_of_mul q))⟩)
  choose Q' hQ' using fun i => mvpoly_poly_le_of_submodule_lem (Q i) i subset_union_left
  choose b' hb' using fun q i => mvpoly_poly_le_of_submodule_lem (b q i) i ((subset_iUnion (fun q => ((b q i).coeffs : Set AlgebraicNumbers)) q).trans subset_union_right)
  choose L ev hL core_arithmetic_iff_lem_206 using (va T).1 ⊥
  choose π hπ _ using (va T).2.1
  choose ζ hζ using fun g l => (T.matrix_linear_iff_lem_150 _).2 ⟨1, _, _, CombinatoricsGraphNs618.artin_galois_eq_lem_2514 (g := g⁻¹) (m.matrix_linear_mem_lem_1776 (ε.symm l)), T.val_fld_3136.2, rfl⟩
  choose c hc1 norm_le_lem_26 using fun i i' g => hk i i' g (π g) (hπ g)
  have R := fun i => polynomial_rings_eq_lem_3886 i N₀ n0 v1
  let h_step_hyp_18916 : T.G → T.F ≃ₐ[AlgebraicNumbers] T.F := fun g => .ofBijective ⟨π g, fun q => T.φ.injective ((hπ g _).trans (by
    rw [show T.φ (algebraMap AlgebraicNumbers T.F q) = _ from linear_recurrence_exists_lem_36 q, matrix_linear_eq_lem_8470]; exact congrArg _ ((T.ρ g⁻¹).commutes q)))⟩
    ⟨(π g).injective, surj_eq_lem_18 va (hπ g)⟩
  let W : ArtinGaloisNs530 D C s K := ⟨T.F, fun y => L (o.sec y), fun y => ev (o.sec y), fun α => h_step_hyp_18916 (invFun o.mat α), T.k,
    fun α => ζ (invFun o.mat α), (algebraMap AlgebraicNumbers T.F).comp κ, r, fun i => ε ((a i).I 0),
    fun i => (X (ε ((a i).I 0)) * ∏ l ∈ A i, X l) * Q' i, fun i => MatrixLinearNs1282 (convexMeasureDef_860 (a i).toSchemesCurvesNs4 (δ _) (κ ∘ γ)) N₀,
    fun i => up (a i).P (Subring.inclusion (R i).2.1) fun e => tensor_liouville_le_lem_2 _ ((a i).d e) ((R i).2.2.2.1 e), fun i => (a i).d, 𝒬, E₀,
    fun i => (a i).E, fun i i' α => c i i' (invFun o.mat α)⟩
  have polynomial_rings_eq_lem_4404 := leftInverse_invFun o.inj.1
  have IsMvpolyPolyLtPred22 : ∀ x f z, W.PolynomialRingsNs1928 (o.pr x) f z ↔ Val ⊥ x f z := fun x f z => by
    obtain ⟨t, e⟩ := (o.im.2 _ _).1 (o.sc _ (polynomial_rings_ne_zero_lem_376 o x)).1.symm
    exact (and_iff_right (polynomial_rings_ne_zero_lem_376 o x)).trans ((hL _ f z).symm.trans (e.symm ▸ ⟨fun h => inv_smul_smul t x ▸ val_eq_of_prime_spectrum_ideal_lem t⁻¹ h, val_eq_of_prime_spectrum_ideal_lem t⟩))
  have matrix_linear_mem_lem_1776 : ∀ l, T.φ (W.ζ 1 l) = T.ι (m.z (ε.symm l)) / T.ι T.ν := fun l => by
    have := hζ (invFun o.mat (o.mat 1)) l
    rw [map_one] at this
    exact this.trans (by rw [← map_one o.mat, polynomial_rings_eq_lem_4404]; simp)
  have wf : ∀ i, W.f i = δ (ε.symm i) ∘ m.z ∘ ε.symm := fun i => funext fun l => T.φ.injective ((map_div₀ _ _ _).trans (by
    rw [matrix_linear_mem_lem_1776, matrix_linear_mem_lem_1776, div_div_div_cancel_right₀ (core_arithmetic_ne_zero_lem_582 T.val_fld_3136.1), Function.comp_apply, Function.comp_apply, hδ _ _ _ (m.matrix_linear_mem_lem_1776 _), pow_one]))
  have core_arithmetic_eq_lem_15206 : ∀ i P, eval₂ W.κ (W.f i) P = δ (ε.symm i) (aeval (m.z ∘ ε.symm) (MvPolynomial.map κ P)) := fun i P => by
    rw [wf, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
  have abs_lt_lem_228 : ∀ i, aeval (m.z ∘ ε.symm) (MvPolynomial.map κ (W.U i)) = N₂ * (a i).u ^ (k i + 1) := fun i => by
    rw [← coreArithmeticDef_482]; simp [W, hQ', mul_left_comm]
  have mvpoly_poly_weighted_homog_le_lem_2 : ∀ i, W.h (W.i i) i 1 = N₂ * δ ((a i).I 0) (a i).u ^ (k i + 1) := fun i => (core_arithmetic_eq_lem_15206 _ _).trans (by
    rw [abs_lt_lem_228, show W.i i = ε _ from rfl, ε.symm_apply_apply, map_mul, map_natCast, map_pow])
  have sl : ∀ i x, W.S i ≤ W.L (o.pr x) ↔ T.ev x (a i).u ≠ 0 := fun i x => ⟨fun h => matrix_linear_ne_zero_lem_798 _ (hδ _) (u0 i) fun f p =>
    ⟨_, (IsMvpolyPolyLtPred22 x f _).1 ⟨polynomial_rings_ne_zero_lem_376 o x, h ((R i).2.1 p), rfl⟩⟩, fun h => (R i).2.2.1 _ (fun f p => ((IsMvpolyPolyLtPred22 x f _).2 (tensor_liouville_eq_zero_lem_4
      ((((pt T m _).1 _).2.1 x h).choose_spec.2 ⟨f, p⟩))).2.1) fun q _ => ((IsMvpolyPolyLtPred22 x _ _).2 (convex_measure_prop_lem_432 ⊥ x q)).2.1⟩
  have core_arithmetic_eq_lem_4396 : ∀ i x (e : W.S i →+* ℂ), W.ArtinGaloisNs1088 (o.pr x) e → (a i).ArtinGaloisNs1958 x (e.comp (Subring.inclusion (R i).2.1)) := fun i x e h => by
    obtain ⟨e', p⟩ := ((pt T m _).1 _).2.1 x ((sl i x).1 fun f p => (h ⟨f, p⟩).2.1)
    exact ⟨p.1, fun f => linear_recurrence_eq_lem_438 (tensor_liouville_eq_zero_lem_4 (p.2 f)) ((IsMvpolyPolyLtPred22 x _ _).1 (h (Subring.inclusion (R i).2.1 f))) ▸ p.2 f⟩
  have un := fun i => inj_exists_lem_38 (convexMeasureDef_860 (a i).toSchemesCurvesNs4 (δ ((a i).I 0)) (κ ∘ γ)) n0
  have witt_subspace_eq_lem_336 : ∀ i, (W.P i).ConvexMeasureSitesNs2 := fun i => artin_galois_eq_lem_1570 (a i).ok.1 (fun e f => Subtype.ext ((convex_measure_prop_lem_1812 i e).2 f).symm) fun e e' f =>
    Subtype.ext (sub_eq_zero.1 (kl i ⁅(a i).d e, (a i).d e'⁆ f fun t => by
      rw [Derivation.commutator_apply, ((a i).ht t).2, ((a i).ht t).2]; split_ifs <;> simp))
  have core_arithmetic_exists_lem_182 : ∀ i, CoreArithmeticNs1252 s (W.S i) := fun i => ⟨isUnit_of_dvd_unit ((Nat.cast_two (R := W.S i)).symm.dvd.trans (Nat.cast_dvd_cast v2))
    (un i), isUnit_of_dvd_unit ((det_le_lem_16 _).dvd.trans ((Int.cast_dvd_cast _ _ (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 v3))).trans
      (Int.cast_natCast N₀).dvd)) (un i)⟩
  have matrix_linear_ne_zero_lem_334 : ∀ i, PolynomialRingsNs526.MatrixLinearNs2828 (W.P i).t := fun i => by
    let := (Subring.inclusion (R i).2.1).toAlgebra
    have := matrix_linear_iff_lem_906 i N₀ n0 v1
    exact schemes_curves_prop_lem_156 (B' := MatrixLinearNs1282 (convexMeasureDef_860 (a i).toSchemesCurvesNs4 (δ ((a i).I 0)) (κ ∘ γ)) N₀) matrix_linear_le_lem_1238 (st i).1
  have core_arithmetic_exists_lem_1208 : PolynomialRingsNs526.CoreArithmeticNs1994 o m ε W (.refl _) := ⟨⟨is, li, rfl⟩, linear_recurrence_exists_lem_36, IsMvpolyPolyLtPred22,
    fun g f => (congrArg (fun g => T.φ (π g f)) (polynomial_rings_eq_lem_4404 g)).trans (hπ g f), fun g l =>
      (congrArg (fun g => T.φ (ζ g l) * T.ι T.ν) (polynomial_rings_eq_lem_4404 g)).trans (by rw [hζ, div_mul_cancel₀ _ (core_arithmetic_ne_zero_lem_582 T.val_fld_3136.1)])⟩
  have polynomial_rings_eq_lem_2634 : ∀ i, ∃ e, (W.U i).IsHomogeneous e := fun i => ⟨_, ((MvPolynomial.isHomogeneous_X _ _).mul
    (.prod _ _ (fun _ => 1) fun _ _ => MvPolynomial.isHomogeneous_X _ _)).mul (.of_map (f := κ) (j.injective.comp
      RingOfIntegers.coe_injective) ((congrArg (MvPolynomial.IsHomogeneous · _) (hQ' i)).mpr ((hQ i).C_mul _)))⟩
  have wz : ∀ i l, T.φ (W.f (W.i i) l) = T.ι (m.z (ε.symm l)) / T.ι (m.z ((a i).I 0)) := fun i l => by
    rw [wf, show W.i i = ε _ from rfl, ε.symm_apply_apply]
    exact (hδ _ _ _ (m.matrix_linear_mem_lem_1776 _)).trans (by rw [pow_one])
  have core_arithmetic_eq_lem_8902 : IsSchemesCurvesExistsPred50 R₀ W := ⟨h_step_hyp_3140, ξ, h_step_hyp_36478, fun i => ⟨fun e => ⟨ε ((a i).I (e.cast (a i).hn).succ), T.φ.injective ((wz i _).trans (by
      rw [ε.symm_apply_apply]; exact ((congrArg T.φ (convex_measure_prop_lem_1812 i e).1).trans ((a i).ht e).1).symm))⟩,
    (Subring.inclusion (R i).2.1 ∘ ρ i) ∘ fun o => o.elim (.inl 0) fun l => .inr (some (ε.symm l)), by
      rintro (_ | l)
      exacts [T.φ.injective ((r1 i).trans (by rw [t0]; exact (linear_recurrence_exists_lem_36 _).symm)), T.φ.injective ((r2 i _).trans (wz i l).symm)],
    schemes_curves_eq_lem_3194 _ (by
      let := (Subring.inclusion (R i).2.1).toAlgebra
      have := matrix_linear_iff_lem_906 i N₀ n0 v1
      have := IsDerivExistsPred14 i
      exact PolynomialRingsNs1708.matrix_linear_prop_of_matrix_det_lem_96 R₀ N₀ s _ _ (MatrixLinearNs1282 (convexMeasureDef_860 (a i).toSchemesCurvesNs4 (δ ((a i).I 0)) (κ ∘ γ)) N₀) (ρ i) (a i).P (W.P i) 𝒬
        ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun e => ⟨rfl, rfl, fun f => Subtype.ext ((convex_measure_prop_lem_1812 i e).2 f).symm⟩⟩ (st i).2.2)⟩⟩
  refine ⟨W, .refl _, core_arithmetic_eq_lem_8902, core_arithmetic_exists_lem_1208, fun _ =>
    ⟨⟨artinGaloisDef_710, h_norm_le_hyp_170, n0, fun f q e => congrArg (algebraMap AlgebraicNumbers T.F) (Subtype.ext ((hj _).trans e.symm))⟩,
      fun i => ⟨?_, ?_, polynomial_rings_eq_lem_2634 i, A i, hA i, dvd_mul_right _ _⟩, fun B p i z => ⟨(a₀ + 1) * 2, M (B, i), b' (B, i), ?_⟩,
      fun i => ⟨matrix_linear_ne_zero_lem_334 i, witt_subspace_eq_lem_336 i, core_arithmetic_exists_lem_182 i, fun _ _ => rfl, fun κ' h => schemes_curves_prop_of_inj_lem_26 κ' (matrix_linear_ne_zero_lem_334 i)
        ((inj_iff_lem_40 κ' _ h fun e => (convex_measure_prop_lem_1812 i e).1).2 (polynomial_rings_eq_lem_3548 i))⟩,
      fun i p e hp e0 F _ _ _ x h => ?_, fun i y e h => ?_, fun i y e₀ w h matrix_linear_iff_lem_906 polynomial_rings_lt_lem_158 => ?_, fun i i' d α h => ?_⟩⟩
  · rw [mvpoly_poly_weighted_homog_le_lem_2, wf, show W.i i = ε _ from rfl, ε.symm_apply_apply, ← Function.comp_assoc, ε.symm.surjective.range_comp, hN]
    exact ((R i).2.2.2.2 _ (u0 i)).trans (witt_subspace_eq_lem_2496 n0 _ _ a₀)
  · rw [mvpoly_poly_weighted_homog_le_lem_2]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (hN.trans_ne (pow_ne_zero _ n0.ne'))) (pow_ne_zero _ ((map_ne_zero T.φ).1 (hδ _ _ _ (a i).hu.1 ▸ div_ne_zero
      (core_arithmetic_ne_zero_lem_582 (u0 i)) (pow_ne_zero _ (core_arithmetic_ne_zero_lem_582 ((PolynomialRingsNs1828.core_arithmetic_mem_lem_318 (a i).toSchemesCurvesNs4).2.choose_spec.2.2.2 (u0 i)))))))
  · have := congrArg (δ (ε.symm i)) (hb (B, i) p)
    rw [map_pow, map_prod, Finset.prod_insert_of_eq_one_if_notMem (f := fun l => δ (ε.symm i) (m.z (ε.symm l)))
      fun _ => (congrFun (wf i) i).symm.trans (div_self z)] at this
    rw [pow_mul, ← Nat.cast_pow, ← hN]
    simp only [core_arithmetic_eq_lem_15206, map_mul, abs_lt_lem_228, hb', MvPolynomial.aeval_C, map_natCast]
    rw [wf]
    refine (congrArg _ this).trans ?_
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
  · have := Fact.mk hp
    obtain ⟨R₁, _, ι, g, y, h1, h2, h3, h4⟩ := (st i).2.1 p e hp (fun z => ((un i).map x).ne_zero ((map_natCast x _).trans
      ((CharP.cast_eq_zero_iff F p _).2 z))) e0 F (x.comp (Subring.inclusion (R i).2.1)) fun f => h _
    obtain ⟨R₂, _, ι', ψ, y', p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := push _ ι h1 x y h3 (iterateFrobenius F p e) h h4
    exact ⟨R₂, _, ι', g.map ψ, y', p1, mvpoly_poly_iff_lem_88.2 (p2 ▸ core_arithmetic_exists_lem_2 h2 ψ), core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨f1, f2, linear_recurrence_eq_lem_228, -⟩ := (a i).fr x _ (core_arithmetic_eq_lem_4396 i x e h)
    refine ⟨f1.imp fun _ => mvpoly_poly_iff_lem_88.2, fun g q => (f2 g (mvpoly_poly_iff_lem_88.1 q).1).imp_right (· (mvpoly_poly_iff_lem_88.1 q)), fun β q => ?_⟩
    have t : ∀ (β : matrixLinearDef_768 D.n) y, CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (D := D) (D' := D) (CoreArithmeticNs3762.matrixMatrixDef_106 β.1) y = arithmeticAction β y := fun β y =>
      congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
    have hm : ∀ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, D.Hom D (CoreArithmeticNs3762.matrixMatrixDef_106 β.1) := fun β q => ⟨PureShimura.L.matrix_linear_eq_lem_11240 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 q), fun y p =>
      (congrArg (· ∈ D.X) (t β y)).mpr (CombinatoricsGraphNs1064.P.polynomial_rings_mem_lem_578 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 q) p)⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, one_pos, hm β q, _, hm _ (inv_mem q), (PureShimura.L.matrix_linear_eq_lem_8980 β).2, (PureShimura.L.matrix_linear_eq_lem_8980 β).1, by simp⟩
    have := linear_recurrence_eq_lem_228 g ((h_step_hyp_14376.core_arithmetic_eq_of_matrix_lem_476 g).2 ⟨β, q, by simp [e]⟩)
    rw [o.eqv, e, t] at this
    exact (congrArg ((a i).E _ * ·) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)).trans this
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨e₁, h1⟩ := (a i).abs_ne_zero_of_mvpoly_poly_lem_22 x w (core_arithmetic_eq_lem_4396 i x _ h).1 matrix_linear_iff_lem_906 polynomial_rings_lt_lem_158
    have : ∀ z, ∃ e : W.S i →+* ℂ, T.ev (o.sec (w z)) (a i).u ≠ 0 → W.ArtinGaloisNs1088 (o.pr (o.sec (w z))) e := fun z => by
      by_cases q : T.ev (o.sec (w z)) (a i).u ≠ 0
      exacts [⟨(W.ev _).comp (Subring.inclusion ((sl i _).2 q)), fun _ f => ⟨polynomial_rings_ne_zero_lem_376 o _, _, rfl⟩⟩, ⟨e₀, (absurd · q)⟩]
    choose e he using this
    refine ⟨e, (h1.eventually_nhds.and (Metric.ball_mem_nhds 0 one_pos)).mono fun z ⟨p, q⟩ => ?_⟩
    obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := p.self_of_nhds
    have t : ∀ f, (e · (Subring.inclusion (R i).2.1 f)) =ᶠ[𝓝 z] (e₁ · f) := fun f => p.mono fun z p =>
      linear_recurrence_eq_lem_438 ((core_arithmetic_eq_lem_4396 i _ _ (he z p.1.1)).2 f) (p.1.2 f)
    refine ⟨(o.sc _ (matrix_linear_iff_lem_906.2.1 z q)).1 ▸ he z p1.1, fun f => ?_, fun u v => (core_arithmetic_ne_zero_lem_70 u v).congr_deriv
      (congrArg (fun M : CoreArithmeticNs1920 s.N ℂ => (M * (a i).E (w z)) u v)
      (Finset.sum_congr rfl fun u _ => congrArg₂ _ (t _).deriv_eq.symm (Matrix.ext fun _ _ => (t _).self_of_nhds.symm)))⟩
    obtain ⟨f', t', e'⟩ := (R i).2.2.1 (Subring.map (W.S i).subtype
      { carrier := {f | DifferentiableAt ℂ (e · f) z}
        mul_mem' := fun p q => by simpa only [mem_setOf_eq, map_mul] using DifferentiableAt.fun_mul p q
        one_mem' := by simp
        add_mem' := fun p q => by simpa only [mem_setOf_eq, map_add] using DifferentiableAt.fun_add p q
        zero_mem' := by simp
        neg_mem' := fun p => by simpa only [mem_setOf_eq, map_neg] using DifferentiableAt.fun_neg p })
      (fun f u => ⟨_, (p2 ⟨f, u⟩).differentiableAt.congr_of_eventuallyEq (t _), rfl⟩) (fun c u => ⟨⟨_, u⟩,
        (differentiableAt_const (c : ℂ)).congr_of_eventuallyEq (p.mono fun z p =>
          linear_recurrence_eq_lem_438 ((IsMvpolyPolyLtPred22 _ _ _).1 (he z p.1.1 ⟨_, u⟩)) (convex_measure_prop_lem_432 ⊥ _ c)), rfl⟩) f.2
    exact (congrArg (fun f => DifferentiableAt ℂ (e · f) z) (Subtype.ext e' : f' = f)).mp t'
  · obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, h⟩
    rw [show W.π (o.mat g) = h_step_hyp_18916 g from congrArg h_step_hyp_18916 (polynomial_rings_eq_lem_4404 g), show W.c i i' (o.mat g) = c i i' g from congrArg _ (polynomial_rings_eq_lem_4404 g)]
    refine ⟨⟨fun e => ⟨fun _ => rfl, fun f => (h_step_hyp_18916 g).symm.injective ?_⟩, (hc1 i i' g).lie, (hc1 i i' g).convexMeasureDef_370, (hc1 i i' g).flat,
      (hc1 i i' g).jac⟩, fun y p q q' => ?_⟩
    · refine (ch i' (.mk' (AddMonoidHom.mk' (fun f => (h_step_hyp_18916 g).symm ((a i).d e (h_step_hyp_18916 g f))) (by simp)).toIntLinearMap
        fun f f' => by simp) f).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ => ((map_mul _ _ _).trans (congrArg₂ _
        (congrArg (fun z => (h_step_hyp_18916 g).symm ((a i).d e (h_step_hyp_18916 g z))) (convex_measure_prop_lem_1812 i' t).1) ((h_step_hyp_18916 g).symm_apply_apply _))).symm
    · obtain ⟨x, rfl⟩ := o.im.1.ge p
      rw [← o.eqv] at q' ⊢
      exact (norm_le_lem_26 i i' g x ((sl i x).1 q) ((sl i' _).1 q')).imp fun _ h => ⟨fun u v => (IsMvpolyPolyLtPred22 _ _ _).2 (h.1 u v), h.2⟩

open MatrixLinearNs1292 (up witt_subspace_le_of_fin_place_ideal_lem_2 abs_lt_lem_418 artin_galois_le_lem_900 artin_galois_le_lem_2222 coeff_ne_zero_lem_18 abs_le_lem_750 det_eq_lem_136 artin_galois_eq_lem_1396 polynomial_rings_eq_lem_4406) in
theorem artin_galois_eq_lem_4420 {F : ℕ → ℕ} (g : PureShimuraBounds.PolynomialRingsNs712 F) (pt : IsPolynomialRingsExistsPred100) (vb : IsSumExistsPred20 F) (sum_exists_of_lin_indep_lem : IsMatrixLinearExistsPred56 F) (galois_mem_lem : IsSchemesCurvesLtPred16 F) (sl : IsSchemesCurvesExistsPred36 F) : IsPrimeValAbsExistsPred (IsCombinatoricsGraphLePred60 F) :=
    fun T D o C₀ m h_step_hyp_14376 C ε R s l H ν 𝒬 E₀ is li matrix_linear_le_lem_2338 sh matrixMatrixDef_114 al => by
  classical
  have b : ContainsSpecialLinear R := matrix_linear_le_lem_2338.2.1.1.1
  obtain ⟨ξ, d₀, d0, d1, mvpolyPolySuppDef_90, el, cl, matrixLinearDef_184⟩ := sum_exists_of_lin_indep_lem (F R) (abs_lt_lem_418 g b)
  have h_norm_le_hyp_170 : C.ζ 3 ∈ M.CardStruct150 (F R) := IntermediateField.subset_adjoin _ _ (PolynomialRingsNs274.polynomial_rings_le_lem_1476 al (witt_subspace_le_of_fin_place_ideal_lem_2 g R))
  obtain ⟨R₂, e2⟩ : ∃ x, F (F R) = x := ⟨_, rfl⟩
  obtain ⟨R₃, matrix_linear_eq_lem_9940⟩ : ∃ x, F R₂ = x := ⟨_, rfl⟩
  obtain ⟨R₄, matrix_linear_eq_lem_662⟩ : ∃ x, F R₃ = x := ⟨_, rfl⟩
  obtain ⟨R₅, matrix_linear_eq_lem_8308⟩ : ∃ x, F R₄ = x := ⟨_, rfl⟩
  have l1 := witt_subspace_le_of_fin_place_ideal_lem_2 g R
  have sqrtNormIntegralDef := (witt_subspace_le_of_fin_place_ideal_lem_2 g _).trans_eq e2
  have core_arithmetic_le_lem_1308 := (witt_subspace_le_of_fin_place_ideal_lem_2 g _).trans_eq matrix_linear_eq_lem_9940
  have core_arithmetic_le_lem_2090 := (witt_subspace_le_of_fin_place_ideal_lem_2 g _).trans_eq matrix_linear_eq_lem_662
  have core_arithmetic_le_lem_6338 := (witt_subspace_le_of_fin_place_ideal_lem_2 g _).trans_eq matrix_linear_eq_lem_8308
  have core_arithmetic_le_lem_4034 : R₅.factorial ≤ F R₅ := (PolynomialRingsNs274.polynomial_rings_le_lem_838 _).trans (artin_galois_le_lem_2222 g (b.trans (by omega)) (k := 1))
  have core_arithmetic_le_lem_1406 : F (F R₅) ≤ IsCombinatoricsGraphLePred60 F R := by rw [← matrix_linear_eq_lem_8308, ← matrix_linear_eq_lem_662, ← matrix_linear_eq_lem_9940, ← e2]; exact MatrixLinearNs1292.up g R 7 99
  have h_dvd_hyp_108 := witt_subspace_le_of_fin_place_ideal_lem_2 g R₅
  have val_fld_3436 := witt_subspace_le_of_fin_place_ideal_lem_2 g (F R₅)
  have det_le_lem_16 : |(matrix_linear_mem_lem_2370 s.L ℤ).det| ≤ R₄ := by
    rw [← matrix_linear_eq_lem_662, ← matrix_linear_eq_lem_9940, ← e2]
    exact abs_le_lem_750 (det_eq_lem_136 g (artin_galois_le_lem_900 g b 3) (((Fintype.card_fin _).trans_le sh.sz.1.1).trans (MatrixLinearNs1292.up g R 0 3)) (artin_galois_eq_lem_1396 g ⟨b, sh.sz.1⟩))
  have linear_recurrence_eq_lem_476 := Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det (R := ℚ) (matrix_linear_mem_lem_2370 s.L ℤ)).trans_ne (sh.submodule_eq_lem_354.1 ▸ sh.submodule_eq_lem_354.2.1.matrix_linear_mem_lem_2370)))
  have h_eq_hyp_4788 : 2 ≤ R := polynomial_rings_eq_lem_4406 b
  rw [e2] at d1 mvpolyPolySuppDef_90 el matrixLinearDef_184
  refine ⟨F R, by omega, R₅.factorial, by omega, l1, R₅.factorial_pos, Nat.factorial_dvd_factorial (by omega), ?_⟩
  have artinGaloisDef_710 : FiniteDimensional ℚ (M.CardStruct150 (F R)) := (congrArg (fun E : PolynomialRingsNs526.CoreArithmeticNs2402 => FiniteDimensional ℚ E) mvpolyPolySuppDef_90.2).mpr
    (IntermediateField.adjoin.finiteDimensional (map_isIntegral_int (algebraMap (M.CardStruct150 (F R)) ℂ) (RingOfIntegers.isIntegral_coe ξ)).tower_top)
  obtain ⟨j, hj⟩ : ∃ j : (M.CardStruct150 (F R)) →+* AlgebraicNumbers, ∀ a, (j a).1 = a :=
    ⟨(IntermediateField.inclusion (le_algebraicClosure ℚ ℂ (M.CardStruct150 (F R)))).toRingHom, fun _ => rfl⟩
  have h_step_hyp_15168 : algebraMap AlgebraicNumbers ℂ ∘ ![j ξ, (d₀ : AlgebraicNumbers)⁻¹] = ![((ξ : (M.CardStruct150 (F R))) : ℂ), (d₀ : ℂ)⁻¹] :=
    funext (Fin.forall_fin_two.2 ⟨hj _, (map_inv₀ (algebraMap AlgebraicNumbers ℂ) _).trans (congrArg _ (map_natCast _ d₀))⟩)
  have schemes_curves_eq_of_prime_lem : ∀ z : AlgebraicNumbers, PolynomialRingsNs410 (F R) z → MatrixLinearNs2678 R₂ ![j ξ, (d₀ : AlgebraicNumbers)⁻¹] z := fun z h =>
    matrix_linear_exists_lem_154 (algebraMap AlgebraicNumbers ℂ) (RingHom.injective _) (by rw [h_step_hyp_15168]; exact el _ (coeff_ne_zero_lem_18 _ h))
  obtain ⟨r, a, -, hk, polynomial_rings_iff_lem_290, pd⟩ := vb T D o C₀ m h_step_hyp_14376 R s l H ν 𝒬 E₀ R₂ _ matrix_linear_le_lem_2338 sh matrixMatrixDef_114 sqrtNormIntegralDef (Fin.forall_fin_two.2
    ⟨coeff_ne_zero_lem_18 (j.comp (algebraMap (𝓞 (M.CardStruct150 (F R))) (M.CardStruct150 (F R)))) mvpolyPolySuppDef_90.1, PolynomialRingsNs274.poly_coeff_nat_deg_ne_zero_lem (by
      simpa using PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (K := AlgebraicNumbers) (c := d₀) (R := R₂) (by simpa using d1) (by omega))⟩) schemes_curves_eq_of_prime_lem
  choose cs ρ pd r1 r2 using pd
  rw [matrix_linear_eq_lem_9940] at pd
  let e := (Fintype.equivFin {j // (a j).u ≠ 0}).symm
  obtain ⟨W, ψ, h1, h2, h3⟩ := matrix_linear_prop_of_matrix_lem pt h_step_hyp_14376 is li (fun j => a (e j)) (fun j => (e j).2) (fun _ _ => hk _ _) artinGaloisDef_710 j hj h_norm_le_hyp_170
    (N' := R₄.factorial) (R₀ := IsCombinatoricsGraphLePred60 F R) (ϑ := ![j ξ, (d₀ : AlgebraicNumbers)⁻¹]) d0 R₅.factorial_pos (Nat.dvd_factorial d0 (by omega))
    (Nat.dvd_factorial two_pos (by omega)) (Nat.dvd_factorial linear_recurrence_eq_lem_476 ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le det_le_lem_16)).trans core_arithmetic_le_lem_6338))
    (Nat.factorial_dvd_factorial core_arithmetic_le_lem_6338) rfl rfl (fun i => cs _) rfl (fun c => mvpoly_poly_mem_lem_44 (algebraMap AlgebraicNumbers ℂ) (RingHom.injective _) (by
      rw [h_step_hyp_15168, show algebraMap AlgebraicNumbers ℂ (j c) = _ from hj _]
      refine Subring.closure_mono ?_ (cl c)
      rintro _ (rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩])) (fun c p => by
      obtain ⟨k, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := polynomial_rings_iff_lem_290 c p
      exact ⟨k, fun j => b (e j), fun j => matrix_linear_mem_lem_2426 (fun z h => core_arithmetic_mem_lem_864 (schemes_curves_eq_of_prime_lem z h)) (mvpoly_poly_eq_lem_1986 _), polynomial_rings_eq_lem_4406.trans (Fintype.sum_of_injective
        (fun j => (e j).1) (Subtype.val_injective.comp e.injective) _ _ (fun j q => mul_eq_zero_of_right _
          (not_not.1 fun z => q ⟨e.symm ⟨j, z⟩, by simp⟩)) fun _ => rfl).symm⟩) (fun i => ρ (e i)) (fun i => r1 _ 0) (fun i => r2 _)
    (matrix_linear_le_lem_2338.2.1.1.2.2.2.2.1.trans (by omega)) ⟨PolynomialRingsNs274.polynomial_rings_le_lem_1476 mvpolyPolySuppDef_90.1 (by omega), mvpolyPolySuppDef_90.2⟩ (fun i => PolynomialRingsNs1708.matrix_linear_eq_lem_128 (pd _).1) fun i N MatrixLinearNs996 complexAnalyticDef_58 iso => by
      have e1 := galois_mem_lem R₃ _ _ (ρ (e i)) (b.trans (by omega)) (pd _).1 _ _ N (fun b => ((pd _).2.1 b).1) MatrixLinearNs996 complexAnalyticDef_58
      rw [matrix_linear_eq_lem_662] at e1
      have := sl R₄ _ _ (ρ (e i)) (b.trans (by omega)) (schemes_curves_eq_lem_1992 core_arithmetic_le_lem_2090 (pd _).1) s l H ν 𝒬 _ (schemes_curves_eq_lem_2730 (by omega) sh) (a (e i)).ok.1
        (schemes_curves_eq_lem_3142 core_arithmetic_le_lem_2090 (pd _)) iso e1 _ R₅.factorial_pos (by rw [matrix_linear_eq_lem_8308])
      exact ⟨e1, this.1, schemes_curves_eq_lem_2674 ((g.mono core_arithmetic_le_lem_4034).trans core_arithmetic_le_lem_1406) this.2⟩
  exact ⟨W, ψ, h1, h2, fun p v hp n => matrixLinearDef_184 p hp (not_le.1 fun h => n (hp.dvd_factorial.2 (by omega))) v.V v.lt, h3⟩

end PureShimura.MatrixLinearNs2048.PolynomialRingsNs1828.N
