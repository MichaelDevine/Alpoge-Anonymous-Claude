import Proofs.ArtinGalois.ArtinGaloisNs2208AbelianHeights160
import Proofs.PolynomialRings.PolynomialRingsNs762ValSumEq12
import Proofs.ArtinGalois.MatrixLinearNs2212Mono
import Proofs.CoreArithmetic.WSchemesCurvesNs264
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs740.Y
open MvPolynomial IntermediateField Set GT
open ArtinGaloisNs3042 (polyIdealPrimeDef)
open Fintype (card)
section fields
variable {k F K L σ τ : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K]
theorem convex_measure_mem_lem_12 {z : σ → K} {P : MvPolynomial σ k} : P ∈ polyIdealPrimeDef k z ↔ aeval z P = 0 := Iff.rfl
theorem ideal_mem_lem_218 {z : σ → K} {x : σ → F} (h : polyIdealPrimeDef k z ≤ polyIdealPrimeDef k x) (f : τ → σ) : polyIdealPrimeDef k (z ∘ f) ≤ polyIdealPrimeDef k (x ∘ f) := fun P m => by
  rw [convex_measure_mem_lem_12, ← aeval_rename] at m ⊢
  exact h m
theorem IsAbelianHeightsLePred24 [IsAlgClosed k] {a : K} (h : IsAlgebraic k a) : ∃ c, algebraMap k K c = a :=
  minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))
theorem ext [IsAlgClosed F] [Finite τ] {η' : σ → K} {η : σ → F} (h : polyIdealPrimeDef k η' = polyIdealPrimeDef k η) (x' : τ → K) {A : MvPolynomial (σ ⊕ τ) k} (hA : A ∉ polyIdealPrimeDef k (Sum.elim η' x')) :
    ∃ x : τ → F, polyIdealPrimeDef k (Sum.elim η' x') ≤ polyIdealPrimeDef k (Sum.elim η x) ∧ A ∉ polyIdealPrimeDef k (Sum.elim η x) := by
  obtain ⟨K₀, _, _, h_eq_hyp_66, j, j', rfl, rfl⟩ := ArtinGaloisNs3042.PolynomialRingsNs762.MvpolyPolyStruct6 h
  obtain ⟨t, ht⟩ : ∃ t : MvPolynomial (σ ⊕ τ) k → MvPolynomial τ K₀, ∀ (M : Type) [Field M] [Algebra k M] (i : K₀ →ₐ[k] M) (y : τ → M) B,
      eval₂ i.toRingHom y (t B) = aeval (Sum.elim (i ∘ h_eq_hyp_66) y) B := ⟨aeval (Sum.elim (C ∘ h_eq_hyp_66) X), fun M _ _ i y B => by
    induction B using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, eval₂_add, hp, hq, map_add]
    | mul_X p l hp =>
      rw [map_mul, eval₂_mul, hp, map_mul, aeval_X, aeval_X]
      cases l <;> simp⟩
  let _ := j.toRingHom.toAlgebra
  let _ := j'.toRingHom.toAlgebra
  have : (polyIdealPrimeDef K₀ x').IsPrime := RingHom.ker_isPrime _
  have a : t A ∉ vanishingIdeal K₀ (zeroLocus F (polyIdealPrimeDef K₀ x')) := by
    rw [IsPrime.vanishingIdeal_zeroLocus]
    exact fun m => hA ((ht K j x' A).symm.trans m)
  obtain ⟨x, hx⟩ := not_forall.1 a
  obtain ⟨m, n⟩ := not_imp.1 hx
  exact ⟨x, fun B b => (ht F j' x B).symm.trans (m _ ((ht K j x' B).trans b)), fun b => n ((ht F j' x A).trans b)⟩
theorem nat_deg_val_ne_zero_lem (matrix_linear_mem_of_mvpoly_poly_lem_134 : MatrixLinearNs2212.IsFinrankExistsPred134) [IsAlgClosed F] [Finite σ] [Finite τ] {η : σ → F} {ξ : τ → F} {I : Ideal (MvPolynomial (σ ⊕ τ) k)} (a : I ≤ polyIdealPrimeDef k (Sum.elim η ξ))
    (b : ∀ A ∈ polyIdealPrimeDef k η, rename Sum.inl A ∈ I) (c : ∀ x, I ≤ polyIdealPrimeDef k (Sum.elim η x) → polyIdealPrimeDef k (Sum.elim η ξ) ≤ polyIdealPrimeDef k (Sum.elim η x)) : polyIdealPrimeDef k (Sum.elim η ξ) ∈ I.minimalPrimes := by
  refine ⟨⟨RingHom.ker_isPrime _, a⟩, fun q ⟨p, l⟩ l' A m => by_contra fun n => ?_⟩
  obtain ⟨E, _, _, _, _, _, -, h⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 k F
  obtain ⟨z, rfl⟩ := (h (σ ⊕ τ)).1 q p
  rw [← Sum.elim_comp_inl_inr z] at n l l'
  obtain ⟨x, u, v⟩ := ext (η := η) (le_antisymm (ideal_mem_lem_218 l' Sum.inl) fun B m => by
    have := l (b B m)
    rwa [convex_measure_mem_lem_12, aeval_rename] at this) _ n
  exact v (c x (l.trans u) m)
theorem absDef_30 (ζ : σ → F) {W : IntermediateField k F} (le : W ≤ adjoin k (range ζ)) (CoreArithmeticNs2152 : W ≠ ⊥) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (z : σ → K) (i : W →ₐ[k] K) (u : W),
    polyIdealPrimeDef k z = polyIdealPrimeDef k ζ ∧ adjoin k (range z) = ⊤ ∧ ¬ ∃ c, algebraMap k K c = i u := by
  obtain ⟨u, m, n⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 CoreArithmeticNs2152)
  let z : σ → adjoin k (range ζ) := fun i => ⟨ζ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  refine ⟨adjoin k (range ζ), inferInstance, inferInstance, z, inclusion le, ⟨u, m⟩, Ideal.ext fun P => ?_,
    UniformBounds.ArtinGaloisNs2750.matrix_linear_prop_lem_2282 _ _ (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨z i, ⟨i, rfl⟩, rfl⟩)), fun ⟨c, e⟩ => n (mem_bot.2 ⟨c, congrArg Subtype.val e⟩)⟩
  rw [convex_measure_mem_lem_12, convex_measure_mem_lem_12, show aeval ζ P = (adjoin k (range ζ)).val (aeval z P) from (comp_aeval_apply z (adjoin k (range ζ)).val P).symm, map_eq_zero (adjoin k (range ζ)).val]
variable [Algebra F L] [Algebra k L] [IsScalarTower k F L]
theorem complexAnalyticDef_134 (j : K →ₐ[k] L) (li : ∀ (ι : Type) (ψ : ι → K), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ)) {z : σ → K} {x : σ → F} (h : polyIdealPrimeDef k z ≤ polyIdealPrimeDef k x)
    {P : MvPolynomial σ F} (hP : aeval (j ∘ z) P = 0) : eval x P = 0 := by
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (((LinearMap.ker (aeval z : _ →ₐ[k] K).toLinearMap).liftQ (aeval x : _ →ₐ[k] F).toLinearMap fun Q m => h m).comp
    (aeval z : _ →ₐ[k] K).toLinearMap.quotKerEquivRange.symm.toLinearMap)
  have e : ∀ Q : MvPolynomial σ k, l (aeval z Q) = aeval x Q := fun Q => by
    have := LinearMap.congr_fun hl ⟨aeval z Q, Q, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    exact this.trans (congrArg _ (LinearMap.quotKerEquivRange_symm_apply_image (aeval z : _ →ₐ[k] K).toLinearMap Q ⟨Q, rfl⟩))
  let ψ := Module.Basis.ofVectorSpace k K
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 (li _ ψ ψ.linearIndependent))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : L →ₗ[F] F, ∀ v, Λ (j v) = l v := ⟨(Finsupp.linearCombination F (l ∘ ψ)).comp r, LinearMap.congr_fun (ψ.ext (f₁ :=
    (((Finsupp.linearCombination F (l ∘ ψ)).comp r).restrictScalars k).comp j.toLinearMap) (f₂ := l) fun b => by
      have := LinearMap.congr_fun hr (Finsupp.single b 1)
      simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, Function.comp_apply, LinearMap.id_apply] at this
      simp [this])⟩
  have : ∀ P : MvPolynomial σ F, Λ (aeval (j ∘ z) P) = eval x P := fun P => by
    induction P using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | monomial m c =>
      have a : aeval (j ∘ z) (monomial m c) = c • j (aeval z (monomial m (1 : k))) := by simp [aeval_monomial, Algebra.smul_def, map_finsuppProd]
      rw [a, map_smul, hΛ, e]
      simp [aeval_monomial, eval_monomial]
  rw [← this, hP, map_zero]
theorem witt_subspace_eq_lem_746 (j : K →ₐ[k] L) (z : σ → K) (P : MvPolynomial σ k) : aeval (j ∘ z) (MvPolynomial.map (algebraMap k F) P) = j (aeval z P) :=
  (aeval_map_algebraMap F _ P).trans (comp_aeval_apply z j P).symm
variable [IsAlgClosed k] [CharZero k]
theorem abs_le_of_sum_lem (down : UniformBounds.MatrixLinearNs2428) [Finite σ] (j : K →ₐ[k] L) (polynomial_rings_eq_lem_3548 : ∀ (ι : Type) (y : ι → K), AlgebraicIndependent k y → AlgebraicIndependent F (j ∘ y)) (w : σ → K)
    (g : GeneralType F (adjoin F (range (j ∘ w)))) {u : K} (u0 : ¬ ∃ c, algebraMap k K c = u) (hu : j u ∈ adjoin F (range (j ∘ w))) :
    GeneralType k (adjoin k (range w)) ∧ adjoin k (range w) ≠ ⊥ := by
  rw [range_comp, ← UniformBounds.ArtinGaloisNs2208.artin_galois_mem_lem_1370] at g hu
  refine ⟨?_, fun z => u0 (IsAbelianHeightsLePred24 (by_contra fun n => ?_))⟩
  · have f := essFiniteType_iff.2 (fg_adjoin_of_finite (F := k) (finite_range w))
    generalize adjoin k (range w) = W at g f
    let j' : W →ₐ[k] adjoin F (j '' W) := ⟨(j.comp W.val : W →+* L).codRestrict _ fun a => subset_adjoin F _ ⟨a, a.2, rfl⟩, fun c => Subtype.ext ((j.comp W.val).commutes c)⟩
    have t : adjoin F (range j') = ⊤ := UniformBounds.ArtinGaloisNs2750.matrix_linear_prop_lem_2282 _ _ (adjoin.mono _ _ _ fun _ ⟨a, m, e⟩ => ⟨j' ⟨a, m⟩, ⟨_, rfl⟩, e⟩)
    obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' k W
    have i0 : AlgebraicIndependent k (W.val ∘ y) := hy.1.map' (f := W.val) Subtype.val_injective
    have i : AlgebraicIndependent F (j' ∘ y) := AlgebraicIndependent.of_comp (adjoin F (j '' W)).val (polynomial_rings_eq_lem_3548 ι (W.val ∘ y) i0)
    exact down k F _ W j' (fg_top_iff.2 f) ⟨t, (i.isTranscendenceBasis_iff_isAlgebraic.2 (UniformBounds.CoreArithmeticNs3646.mvpoly_poly_exists_of_ideal_prime_lem j' hy t)).cardinalMk_eq_trdeg.symm.trans hy.cardinalMk_eq_trdeg⟩ g
  · have a := algebraicIndependent_unique_type_iff.1 (polynomial_rings_eq_lem_3548 Unit (fun _ => u) (algebraicIndependent_unique_type_iff.2 n))
    rw [z, ← adjoin_empty, UniformBounds.ArtinGaloisNs2208.artin_galois_mem_lem_1370, image_empty, adjoin_empty] at hu
    obtain ⟨c, e⟩ := mem_bot.1 hu
    exact a (e ▸ isAlgebraic_algebraMap c : IsAlgebraic F (j u))
omit [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Field L] in
variable (F) in
theorem up (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) [IsAlgClosed F] (f : UniformBounds.ArtinGaloisNs k K) : ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra k L) (_ : IsScalarTower k F L) (j : K →ₐ[k] L),
    (∀ (ι : Type) (y : ι → K), AlgebraicIndependent k y → AlgebraicIndependent F (j ∘ y)) ∧
    ∀ (ι : Type) [Finite ι] (z : ι → K) (P : MvPolynomial ι F), aeval (j ∘ z) P = 0 ↔ ∀ x : ι → F, polyIdealPrimeDef k z ≤ polyIdealPrimeDef k x → eval x P = 0 := by
  obtain ⟨L, _, _, _, _, j, fr⟩ := sum_iff_lem_44.2 k K f F
  have li := (sum_iff_lem_44.1 k F L K j f (fun a h => mem_bot.2 (IsAbelianHeightsLePred24 h)) fr).2.1
  refine ⟨L, _, _, _, ‹_›, j, fun ι y h => algebraicIndependent_iff.2 fun P e => MvPolynomial.funext fun x => ?_, fun ι _ z P => ⟨fun e x h => complexAnalyticDef_134 j li h e, fun h => ?_⟩⟩
  · rw [map_zero]
    exact complexAnalyticDef_134 j li (fun Q m => by rw [algebraicIndependent_iff.1 h Q m]; exact zero_mem _) e
  have p : (polyIdealPrimeDef F (j ∘ z)).IsPrime := RingHom.ker_isPrime _
  have l : (polyIdealPrimeDef k z).map (MvPolynomial.map (algebraMap k F)) ≤ polyIdealPrimeDef F (j ∘ z) := Ideal.map_le_iff_le_comap.2 fun Q m => (witt_subspace_eq_lem_746 j z Q).trans (by rw [convex_measure_mem_lem_12.1 m, map_zero])
  refine p.radical_le_iff.2 l ((vanishingIdeal_zeroLocus_eq_radical (K := F) _).le fun x m => h x fun Q n => ?_)
  exact (aeval_map_algebraMap F x Q).symm.trans (m _ (Ideal.mem_map_of_mem _ n))
end fields
open PolynomialRingsNs (ArtinGaloisStruct462)
open MatrixLinearNs2212
open ArtinGaloisNs2964 (MatrixLinearNs1586)
variable {K σ μ : Type} [Field K] [Algebra ArtinGaloisStruct462 K] {g : ℕ}
theorem matrix_linear_exists_of_poly_lem (matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2) (o : 1 ≤ g) {P : MvPolynomial (Option Empty) ArtinGaloisStruct462} (p : PolynomialRingsNs8 g P) {κ : Empty → K} {a a' : K} (h : aeval (·.elim a κ) P = 0) (h' : aeval (·.elim a' κ) P ≠ 0) :
    ∃ c, MatrixLinearNs1586 (U 1 g) c ∧ algebraMap ArtinGaloisStruct462 K c = a := by
  have e : ∀ b : K, (fun o : Option Empty => o.elim b κ) = fun _ => b := fun b => funext fun o => by
    cases o with
    | none => rfl
    | some x => exact x.elim
  rw [e] at h h'
  have v : ∀ b : K, Polynomial.aeval b (aeval (fun _ => Polynomial.X) P : Polynomial ArtinGaloisStruct462) = aeval (fun _ => b) P := fun b => by
    rw [comp_aeval_apply]
    simp only [Polynomial.aeval_X]
  obtain ⟨c, rfl⟩ := IsAbelianHeightsLePred24 (k := ArtinGaloisStruct462) (a := a) ⟨_, fun z => h' (by rw [← v, z, map_zero]), (v a).trans h⟩
  have i : (fun _ : Option Empty => ()).Injective := fun _ _ _ => Subsingleton.elim _ _
  refine ⟨c, (matrix_linear_eq_of_mvpoly_poly_lem_274 ArtinGaloisStruct462 Unit Empty g (by simpa using o)).2.2.2.2.2.1 _ ⟨rename (fun _ => ()) P, fun z => h' ?_, p.core_arithmetic_eq_lem_22754 o i, (algebraMap ArtinGaloisStruct462 K).injective ?_⟩, rfl⟩
  · rw [rename_injective _ i (z.trans (map_zero _).symm), map_zero]
  · rw [aeval_rename, map_zero, ← h]
    exact comp_aeval_apply _ (Algebra.ofId ArtinGaloisStruct462 K) P
theorem lift {a : MvPolynomial σ K} (d : a.totalDegree ≤ g) (h : ∀ α, ∃ c, MatrixLinearNs1586 g c ∧ algebraMap ArtinGaloisStruct462 K c = a.coeff α) : ∃ b, PolynomialRingsNs8 g b ∧ MvPolynomial.map (algebraMap ArtinGaloisStruct462 K) b = a := by
  classical
  choose c n e using h
  have i := (algebraMap ArtinGaloisStruct462 K).injective
  have : MvPolynomial.map (algebraMap ArtinGaloisStruct462 K) (∑ α ∈ a.support, monomial α (c α)) = a := by
    simp only [map_sum, map_monomial, e]
    exact a.as_sum.symm
  refine ⟨_, ⟨?_, fun α => ?_⟩, this⟩
  · rw [totalDegree, ← support_map_of_injective _ i, this]
    exact d
  · rw [i ((coeff_map _ _ α).symm.trans ((congrArg (·.coeff α) this).trans (e α).symm))]
    exact n α
theorem fin (matrixMatrixDef_114 : MatrixLinearNs502) (h_step_hyp_45510 : IsMvpolyPolyIdealExistsPred58) [Fintype σ] [Fintype μ] (cd : card σ + card (σ ⊕ μ) ≤ g) (o : 2 ≤ g) {I : Ideal (MvPolynomial σ ArtinGaloisStruct462)} (hI : ArtinGaloisNs164 g I) {z : σ → K}
    (mp : polyIdealPrimeDef ArtinGaloisStruct462 z ∈ I.minimalPrimes) {a : Option μ → MvPolynomial σ ArtinGaloisStruct462} (ha : ∀ l, PolynomialRingsNs8 g (a l)) (a0 : aeval z (a none) ≠ 0) {w : μ → K}
    (hw : ∀ i, aeval z (a none) * w i = aeval z (a (some i))) {Q : MvPolynomial μ ArtinGaloisStruct462} (q0 : Q ∉ polyIdealPrimeDef ArtinGaloisStruct462 w) (hQ : PolynomialRingsNs8 g Q) (F : IntermediateField ℚ ArtinGaloisStruct462)
    (hF : ∀ l α, (a l).coeff α ∈ F) (h : ∀ y : μ → ArtinGaloisStruct462, (∀ i, y i ∈ F) → polyIdealPrimeDef ArtinGaloisStruct462 w ≤ polyIdealPrimeDef ArtinGaloisStruct462 y → eval y Q = 0) :
    ∃ P ∉ polyIdealPrimeDef ArtinGaloisStruct462 z, PolynomialRingsNs8 (U 71 g) P ∧ ∀ y : σ → ArtinGaloisStruct462, (∀ i, y i ∈ F) → I ≤ polyIdealPrimeDef ArtinGaloisStruct462 y → eval y P = 0 := by
  have c0 := Fintype.card_sum (α := σ) (β := μ)
  have l1 := core_arithmetic_le_lem_1462 25 g
  have sqrtNormIntegralDef := core_arithmetic_le_lem_1462 60 g
  have core_arithmetic_le_lem_1308 := core_arithmetic_le_lem_1462 69 g
  have polynomial_rings_eq_lem := (h_step_hyp_45510 K σ μ g (by omega)).2.1 I hI
  have matrix_linear_le_lem_2338 : CoreArithmeticNs930 (U 60 g) (Sum.elim z w) := ((h_step_hyp_45510 K σ (σ ⊕ μ) (U 25 g) (by omega)).1 z _ ⟨by omega, polynomial_rings_eq_lem _ mp⟩ fun l => by
    cases l with
    | inl i => exact artin_galois_eq_lem_7196 z (by omega) i
    | inr i => exact ⟨_, _, (ha _).mono l1, (ha _).mono l1, a0, hw i⟩).mono (MatrixLinearNs192 le_rfl)
  obtain ⟨P, p0, hP, val_iff_lem_160⟩ := ((h_step_hyp_45510 K σ μ (U 69 g) (by omega)).2.2.1 _ mp.1.1).1
  refine ⟨P, p0, hP.mono (MatrixLinearNs192 le_rfl), fun y m l => by_contra fun n => ?_⟩
  have gp : ∀ A, PolynomialRingsNs8 (U 69 g) A → aeval y A = 0 → A ∈ polyIdealPrimeDef ArtinGaloisStruct462 z := fun A s e => by_contra fun c => by
    obtain ⟨B, rfl⟩ := val_iff_lem_160 A c s
    exact n ((map_mul (aeval y) A B).trans (by rw [e, zero_mul]))
  have : (polyIdealPrimeDef ArtinGaloisStruct462 y).IsPrime := RingHom.ker_isPrime _
  obtain ⟨q, mvpolyPolyMvpolyDef_106, lq⟩ := Ideal.exists_minimalPrimes_le l
  have s : CoreArithmeticNs3798 (U 69 g) z y := (CoreArithmeticNs4008.self z).matrix_linear_le_lem_2338 ⟨(mp.2 mvpolyPolyMvpolyDef_106.1 ((polynomial_rings_eq_lem q mvpolyPolyMvpolyDef_106).le fun A u v => gp A (v.mono core_arithmetic_le_lem_1444) (lq u))).trans lq, gp⟩
  obtain ⟨w', s'⟩ := (matrixMatrixDef_114 ArtinGaloisStruct462 σ μ (U 60 g) (by omega) inferInstance).1 K z y w (s.norm_sum_le_lem (MatrixLinearNs192 le_rfl))
  have le : polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim z w) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim y w') := matrix_linear_le_lem_2338.2.le fun A u v => (s' A v).1 u
  have sumDef_200 : aeval y (a none) ≠ 0 := fun e => a0 ((s _ ((ha _).mono core_arithmetic_le_lem_1308)).2 e)
  have artinGaloisDef_1050 : ∀ l, aeval y (a l) ∈ F := fun l => eval₂_mem (fun α _ => hF l α) m
  have IsPolynomialRingsLtPred96 : ∀ i, w' i ∈ F := fun i => by
    have := @le (rename Sum.inl (a none) * X (Sum.inr i) - rename Sum.inl (a (some i))) (by
      rw [convex_measure_mem_lem_12, map_sub, map_mul, aeval_rename, aeval_rename, aeval_X]
      exact sub_eq_zero.2 (hw i))
    rw [convex_measure_mem_lem_12, map_sub, map_mul, aeval_rename, aeval_rename, aeval_X, sub_eq_zero, mul_comm] at this
    exact (eq_div_of_mul_eq sumDef_200 this : w' i = _) ▸ div_mem (artinGaloisDef_1050 _) (artinGaloisDef_1050 _)
  have := (s' _ ((hQ.mono sqrtNormIntegralDef).core_arithmetic_eq_lem_22754 (by omega) Sum.inr_injective)).2 (by rw [aeval_rename]; exact h w' IsPolynomialRingsLtPred96 (ideal_mem_lem_218 le Sum.inr))
  rw [aeval_rename] at this
  exact q0 this
open UniformPoints2.W in
theorem core_arithmetic_lt_lem_330 (u : ∀ i g, U i g ≤ SchemesCurvesNs264 7 ((20 + 1) * i) g) {C₁ C₂ C₃ : ℕ → ℕ} (b₁ : ∀ s, C₁ s ≤ SchemesCurvesNs264 8 (100 ^ 1) s) (b₂ : ∀ s, C₂ s ≤ SchemesCurvesNs264 7 (100 ^ 4) s) (b₃ : ∀ s, C₃ s ≤ SchemesCurvesNs264 19 (100 ^ 2) s) :
    ∃ g₀ g₂ g₄ : ℕ → ℕ, ∀ s, 3 * (s + C₁ s * s) + C₁ s + 4 ≤ g₀ s ∧ U 1 (C₂ (U 25 (g₀ s)) + U 25 (g₀ s)) ≤ g₂ s ∧ C₃ (U 35 (g₂ s)) + U 35 (g₂ s) ≤ g₄ s ∧
      U 71 (g₄ s) ≤ SchemesCurvesNs264 19 (100 ^ 3) s := by
  refine ⟨_, _, _, fun s => ⟨le_rfl, le_rfl, le_rfl, ?_⟩⟩
  have a : AbelianHeightsNs314 19 100 s (C₁ s) := (AbelianHeightsNs314.matrix_linear_exists_lem_20 (j := 0) (b₁ s) .coreArithmeticDef_56).mono
  have a0 : AbelianHeightsNs314 19 105 s (3 * (s + C₁ s * s) + C₁ s + 4) := .computable_eq_lem_30 (.add (.mul .abelian_heights_le_lem_14 (.add .coreArithmeticDef_56 (.mul a .coreArithmeticDef_56))) a.mono)
  generalize 3 * (s + C₁ s * s) + C₁ s + 4 = g₀ at a0
  have a1 : AbelianHeightsNs314 19 1000 s (U 25 g₀) := (AbelianHeightsNs314.matrix_linear_exists_lem_20 (u 25 g₀) a0).mono
  generalize U 25 g₀ = g₁ at a1
  have n : AbelianHeightsNs314 19 2 s (100 ^ 4) := .pow .abelian_heights_le_lem_14 .abelian_heights_le_lem_14
  have a2 : AbelianHeightsNs314 19 1002 s (C₂ g₁) := AbelianHeightsNs314.abs_le_lem_10 (k := 18) ((b₂ g₁).trans (core_arithmetic_le_lem_1754 (by omega) le_rfl le_rfl)) a1 n.mono
  have a3 : AbelianHeightsNs314 19 2000 s (U 35 (U 1 (C₂ g₁ + g₁))) := (AbelianHeightsNs314.matrix_linear_exists_lem_20 (u 35 _) (AbelianHeightsNs314.matrix_linear_exists_lem_20 (u 1 _) (a2.add a1.mono))).mono
  generalize U 35 (U 1 (C₂ g₁ + g₁)) = g₃ at a3
  have polynomial_rings_le_lem_1128 : AbelianHeightsNs314 19 12000 s (C₃ g₃) := (AbelianHeightsNs314.matrix_linear_exists_lem_20 (b₃ g₃) a3).mono
  exact (AbelianHeightsNs314.matrix_linear_exists_lem_20 (u 71 _) (polynomial_rings_le_lem_1128.add a3.mono)).mono
end UniformPoints2.ArtinGaloisNs740.Y
