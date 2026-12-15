import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.ArtinGalois.CombinatoricsGraphNs268Den

set_option autoImplicit false
noncomputable section
namespace UniformBounds.CombinatoricsGraphNs268
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Set
open DynamicalSetting (ArtinGaloisStruct462)
section
variable {k Ω R L B Λ S I I' : Type} [Field k] [Field Ω] [Field R] [Field L] [Field B] [Algebra Ω R] [Algebra Ω L] [Algebra Ω B] {r : ℕ} (ψ : Fin r → R)
theorem combinatorics_graph_eq_lem_2544 [Fintype I] [Fintype I'] {ι : I → R →ₐ[Ω] L} (h : MatrixLinearDefsNs2 ι) (e : I' ≃ I) : MatrixLinearDefsNs2 (ι ∘ e) :=
  ⟨(e.iSup_comp (g := fun i => (ι i).fieldRange)).trans h.1, by rw [Fintype.card_congr e]; exact h.2⟩
variable [Fintype Λ]
theorem prod_eq_lem_328 [Fintype S] (ι : (Λ × S) × Fin r → R →ₐ[Ω] L) : matrix_linear_le_of_matrix_lem_2 ψ ι = ∏ l, matrix_linear_le_of_matrix_lem_2 ψ (ι ∘ artinGaloisDef_44 l) := Fintype.prod_prod_type _
theorem prod_mem_lem_36 [Fintype S] (ι : (Λ × S) × Fin r → R →ₐ[Ω] L) (π : Λ → Equiv.Perm (S × Fin r)) : matrix_linear_le_of_matrix_lem_2 ψ (ι ∘ artinGaloisDef_4 π) = ∏ l, matrix_linear_le_of_matrix_lem_2 ψ ((ι ∘ artinGaloisDef_44 l) ∘ π l) :=
  (prod_eq_lem_328 ψ _).trans (Finset.prod_congr rfl fun l _ => congrArg (matrix_linear_le_of_matrix_lem_2 ψ) (artin_galois_eq_lem_4402 π ι l))
theorem combinatorics_graph_le_lem_3150 (F : Type) [Field F] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (ι : Λ × Fin r → R →ₐ[Ω] L) : ∀ x ∈ Φ k ψ ι, x ∈ Φ F ψ ι :=
  show Φ k ψ ι ≤ (Φ F ψ ι).restrictScalars k from adjoin_le_iff.2 (subset_adjoin F _)
variable [Algebra k B] [Algebra k L] (α : B →ₐ[k] L) {j : Λ × Fin r → R →ₐ[Ω] B} {j' : Λ × Fin r → R →ₐ[Ω] L}
theorem matrix_linear_eq_lem_8840 (h : ∀ i a, α (j i a) = j' i a) : α (matrix_linear_le_of_matrix_lem_2 ψ j) = matrix_linear_le_of_matrix_lem_2 ψ j' :=
  matrix_det_prod_eq_lem (α : B →+* L) (fun l a b => j (l, a) (ψ b)) (fun l a b => j' (l, a) (ψ b)) fun l a b => h (l, a) (ψ b)
theorem combinatorics_graph_eq_lem_6242 (h : ∀ i a, α (j i a) = j' i a) (π : Equiv.Perm (Λ × Fin r)) : α (matrix_linear_le_of_matrix_lem_2 ψ (j ∘ π) / matrix_linear_le_of_matrix_lem_2 ψ j) = matrix_linear_le_of_matrix_lem_2 ψ (j' ∘ π) / matrix_linear_le_of_matrix_lem_2 ψ j' := by
  rw [map_div₀, matrix_linear_eq_lem_8840 ψ α h, matrix_linear_eq_lem_8840 ψ α (j := j ∘ π) (j' := j' ∘ π) fun i => h (π i)]
theorem combinatorics_graph_le_lem_1726 (h : ∀ i a, α (j i a) = j' i a) : ∀ x ∈ Φ k ψ j, α x ∈ Φ k ψ j' :=
  show Φ k ψ j ≤ (Φ k ψ j').comap α from adjoin_le_iff.2 (range_subset_iff.2 fun π =>
    show α (matrix_linear_le_of_matrix_lem_2 ψ (j ∘ π) / matrix_linear_le_of_matrix_lem_2 ψ j) ∈ Φ k ψ j' from subset_adjoin _ _ ⟨π, (combinatorics_graph_eq_lem_6242 ψ α h π).symm⟩)
end

theorem tac_step_4 {F L B σ Λ P Q T : Type} [Field F] [Field L] [Field B] [Algebra F L] [Algebra F B] [Fintype σ] [DecidableEq σ] [Fintype Λ] [Fintype Q] [Fintype T]
    {D : σ → Derivation F L L} {O : ValuationSubring L} (o : Over F O) {m c C : ℕ} (α : Λ ⊕ Fin (c * C + c) → B →ₐ[F] L) (ρ : P → B) (x : Q → L) (w₀ : T → B)
    (w : Λ ⊕ Fin (c * C + c) → T → L) (primeSpectrumIdealPrimeSpectrumDef_10 : ∀ l a, w l a = α l (w₀ a)) {f : B} (hf : f ∈ Submodule.span F (range ρ) ^ C) (hw : ∀ a, f * w₀ a ∈ Submodule.span F (range ρ) ^ C)
    {G : L} {h : O.ValueGroup} (g1 : ArtinGaloisNs1958 D O m G (h ^ c)) (g2 : ∀ q, ArtinGaloisNs1958 D O m (G * x q) (h ^ c)) (coreArithmeticDef_2204 : ∀ π : _ → P, ArtinGaloisNs1958 D O m (G * ∏ l, α l (ρ (π l))) (h ^ c))
    (hb : ∀ l, h ≤ ht (w l) O) : ArtinGaloisNs1958 D O (C * m + m) (G ^ C * (∏ l, α l f) * G) (ht x O * ∏ l, ht (w (.inl l)) O)⁻¹ := by
  obtain ⟨u, hu, u0, norm_sum_le_lem_4⟩ := val_exists_lem_122 x O
  choose v core_arithmetic_eq_lem_15176 v0 ev using fun l => val_exists_lem_122 (w l) O
  have h1 : ArtinGaloisNs1958 D O m (G * u) (h ^ c) := by
    rcases hu with e | ⟨π, e⟩
    · rw [e, mul_one]; exact g1
    · rw [← e]; exact g2 π
  have h2 : ∀ l, ∃ f' ∈ Submodule.span F (range ρ) ^ C, α l f' = α l f * v l := fun l => by
    rcases core_arithmetic_eq_lem_15176 l with e | ⟨a, e⟩
    · exact ⟨f, hf, by rw [e, mul_one]⟩
    · exact ⟨_, hw a, by rw [map_mul, ← e, primeSpectrumIdealPrimeSpectrumDef_10]⟩
  choose f' hf' coreArithmeticDef_570 using h2
  have h3 : ArtinGaloisNs1958 D O (C * m) (G ^ C * ∏ l, α l (f' l)) ((h ^ c) ^ C) := submodule_abs_le_lem_44 (o := o) le_rfl C (core_arithmetic_eq_lem_17920 α ρ G (submoduleDef_152 D m (h ^ c) F o) coreArithmeticDef_2204 C f' hf')
  have h4 := (h3.mul h1).smul (g' := (u * ∏ l, v l)⁻¹) (γ' := (ht x O * ∏ l, ht (w (.inl l)) O)⁻¹) (by
    rw [map_inv₀, map_mul, map_prod, norm_sum_le_lem_4, Finset.prod_congr rfl fun l _ => ev l, Fintype.prod_sum_type, ← pow_mul, ← pow_add]
    refine val_le_lem_4 ?_ (Finset.prod_ne_zero_iff.2 fun l _ => (val_le_lem_114 _ _).ne')
    have := Finset.pow_card_le_prod Finset.univ (fun l => ht (w (.inr l)) O) _ fun l _ => hb (.inr l)
    rwa [Finset.card_univ, Fintype.card_fin] at this)
  rwa [Finset.prod_congr rfl fun l _ => coreArithmeticDef_570 l, prod_eq_lem_366 _ _ _ u0 v0] at h4

section
variable {F Ω R B L Λ : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Field L] [Algebra F Ω] [Algebra Ω R] [Algebra F R] [IsScalarTower F Ω R]
  [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] [Algebra Ω L] [Algebra F L] [IsScalarTower F Ω L] [Fintype Λ] {r s : ℕ} {ψ : Fin r → R}
theorem gen (hC : IsMatrixDetCardExistsPred) (artinGaloisDef_1580 : ArtinGaloisNs Ω R) (ge : CoreArithmeticNs184 Ω R) (bi : IsArtinGaloisExistsPred242 Ω ψ) (hs : 4 ≤ s) {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (h_eq_hyp_3574 : MatrixLinearDefsNs2 ι) (l : Λ)
    (E₀ : IntermediateField (Φ F ψ ι) L) (h : ∀ i a, ι (artinGaloisDef_44 l i) a ∈ E₀) : E₀ = ⊤ := by
  obtain ⟨-, -, cr⟩ := hC F Ω R artinGaloisDef_1580 ge r ψ bi _ L ι h_eq_hyp_3574
  obtain ⟨e⟩ := IsCoreArithmeticEqPred10 (s := s) (by omega) bi.1
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField Ω L, ∀ x, x ∈ E ↔ x ∈ E₀ := ⟨E₀.toSubfield.toIntermediateField fun a => by
    rw [← (ι (artinGaloisDef_44 l (e none))).commutes a]; exact h _ _, fun _ => Iff.rfl⟩
  have cd : 4 ≤ Fintype.card (Λ × Fin s) := hs.trans ((Fintype.card_fin s).ge.trans (Fintype.card_le_of_injective (Prod.mk l) (Prod.mk_right_injective l)))
  obtain ⟨A, -, hA, hz⟩ := cr cd (e.trans (artinGaloisDef_44 l))
  have h1 : ⨆ i, (ι ((e.trans (artinGaloisDef_44 l)) i)).fieldRange ≤ E := iSup_le fun i => by
    rintro _ ⟨a, rfl⟩
    exact (hE _).2 (h (e i) a)
  have h2 : ⊤ ≤ E := h_eq_hyp_3574.1.ge.trans (iSup_le fun p => by
    obtain ⟨c', ν, hν, h⟩ := hz p
    exact IsConvexMeasureExistsPred2 bi.2.2 E (ι p) A (fun a b => h1 (hA a b)) c' ν (fun a => (hE _).2 (E₀.algebraMap_mem ⟨ν a, hν a⟩)) h)
  exact eq_top_iff.2 fun x _ => (hE x).1 (h2 trivial)

theorem combinatorics_graph_exists_lem_4 (hP : ArtinGaloisStruct596) (hC : IsMatrixDetCardExistsPred) (artinGaloisDef_1580 : ArtinGaloisNs Ω R) (ge : CoreArithmeticNs184 Ω R) (bi : IsArtinGaloisExistsPred242 Ω ψ) {j : Fin s × Fin r → R →ₐ[Ω] B} (pj : MatrixLinearDefsNs2 j)
    {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (h_eq_hyp_3574 : MatrixLinearDefsNs2 ι) (l : Λ) : ∃ (α : B →ₐ[F] L) (β : Φ F ψ j →+* Φ F ψ ι), (∀ i a, α (j i a) = (ι ∘ artinGaloisDef_44 l) i a) ∧
      (∀ a, α (algebraMap Ω B a) = algebraMap Ω L a) ∧ ∀ a, algebraMap _ L (β a) = (α : B →+* L) (algebraMap _ B a) := by
  have := submoduleDef_248 F Ω
  obtain ⟨-, -, -, -, -, -, pB⟩ := hP.2 Ω R artinGaloisDef_1580 ge B _ j pj
  obtain ⟨-, le, -⟩ := hC F Ω R artinGaloisDef_1580 ge r ψ bi _ L ι h_eq_hyp_3574
  obtain ⟨α, hα⟩ := pB L _ ι (artinGaloisDef_44 l) h_eq_hyp_3574
  exact ⟨α.restrictScalars F, ((α : B →+* L).comp (algebraMap (Φ F ψ j) B)).codRestrict _ fun a =>
    le _ (artinGaloisDef_44 l) (combinatorics_graph_le_lem_1726 ψ (α.restrictScalars F) (j' := ι ∘ artinGaloisDef_44 l) hα a a.2), hα, α.commutes, fun _ => rfl⟩

omit [CharZero F] [Algebra F Ω] [Algebra F R] [IsScalarTower F Ω R] [IsScalarTower F Ω B] [IsScalarTower F Ω L] in
theorem card_prod_le_lem_40 {j : Fin s × Fin r → R →ₐ[Ω] B} {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (α : Λ → B →ₐ[F] L) (hα : ∀ l i a, α l (j i a) = (ι ∘ artinGaloisDef_44 l) i a)
    (π : Λ → Equiv.Perm (Fin s × Fin r)) : ∏ l, α l (matrix_linear_le_of_matrix_lem_2 ψ (j ∘ π l) / matrix_linear_le_of_matrix_lem_2 ψ j) = matrix_linear_le_of_matrix_lem_2 ψ (ι ∘ artinGaloisDef_4 π) / matrix_linear_le_of_matrix_lem_2 ψ ι := by
  rw [Finset.prod_congr rfl fun l _ => combinatorics_graph_eq_lem_6242 ψ (α l) (hα l) (π l), Finset.prod_div_distrib, prod_mem_lem_36, prod_eq_lem_328 ψ ι]
end

theorem combinatorics_graph_prop_of_poly_lem_2 {K L : Type} [Field K] [Field L] [Algebra K L] {θ : L} {χ : Polynomial K} (h : adjoin K {θ} = ⊤) (m : χ.Monic) (e : Polynomial.aeval θ χ = 0) :
    Algebra.IsAlgebraic K L := ⟨fun x => artin_galois_prop_lem_878 (F := K) (RingHom.id L) (S := {θ}) (fun a => isAlgebraic_algebraMap a) (by
    rintro _ rfl
    exact ⟨_, m.ne_zero, e⟩) ((core_arithmetic_eq_lem_14466 h).isAlgebraic x)⟩

set_option maxHeartbeats 400000 in
theorem ideal_exists_of_prime_lem (hP : ArtinGaloisStruct596) (hD : IsTotDegExistsPred4) (hC : IsMatrixDetCardExistsPred) {F Ω R B : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Algebra F Ω] [Algebra Ω R] [Algebra F R]
    [IsScalarTower F Ω R] [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] (h_step_hyp_28236 : ArtinGaloisNs F Ω) (artinGaloisDef_1580 : ArtinGaloisNs Ω R) (ge : CoreArithmeticNs184 Ω R) {r : ℕ} {ψ : Fin r → R} (bi : IsArtinGaloisExistsPred242 Ω ψ)
    {m l s : ℕ} (c : ℕ) (hm : 0 < m) (b : Fin l → Ω) (hs : 4 ≤ s) (j : Fin s × Fin r → R →ₐ[Ω] B) (pj : MatrixLinearDefsNs2 j) (al : Algebra.IsAlgebraic (Φ F ψ j) B) :
    ∃ M M' : ℕ, 0 < M ∧ IsMatrixLinearPropPred30 F Ω R (((Fin M ⊕ Fin M') × Fin s) × Fin r) fun L _ _ _ _ ι => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → L) (D : σ → Derivation F L L)
      (g : Ω), g ≠ 0 → ArtinGaloisNs1316 z D → (∀ π : Equiv.Perm (((Fin M ⊕ Fin M') × Fin s) × Fin r), ArtinGaloisNs636 D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • matrix_linear_le_of_matrix_lem_2 ψ (ι ∘ π))) →
      GeneralType F (Φ F ψ ι) ∧ Algebra.IsAlgebraic (Φ F ψ ι) L := by
  have := submoduleDef_248 F Ω
  have := submoduleDef_248 F (Φ F ψ j)
  obtain ⟨schemesCurvesDef_832, -⟩ := hP.2 Ω R artinGaloisDef_1580 ge B _ j pj
  obtain ⟨ideal_zmod_eventually_lem, -⟩ := hC F Ω R artinGaloisDef_1580 ge r ψ bi _ B j pj
  have : FiniteDimensional (Φ F ψ j) B := ArtinGaloisNs.fin (ArtinGaloisNs.top (Φ F ψ j) (ArtinGaloisNs.trans h_step_hyp_28236 schemesCurvesDef_832))
  obtain ⟨θ, χ, T, hT⟩ := mvpoly_poly_exists_lem_76 (K := Φ F ψ j) (algebraMap Ω B ∘ b)
  obtain ⟨C, f, linear_recurrence_eq_lem_96, hf, hw⟩ := den (F := F) (fun π : Equiv.Perm (Fin s × Fin r) => matrix_linear_le_of_matrix_lem_2 ψ (j ∘ π) / matrix_linear_le_of_matrix_lem_2 ψ j)
    ⟨1, by simp only [Equiv.Perm.coe_one, Function.comp_id, div_self ideal_zmod_eventually_lem]⟩ (fun a : T => algebraMap _ B a.1) fun a => a.1.2
  have pos : 0 < C * m + m := Nat.add_pos_right _ hm
  refine ⟨C * m + m, c * C + c, pos, fun L _ _ _ _ ι h_eq_hyp_3574 σ _ _ z D g matrixLinearDef_936 polynomial_rings_iff_lem_218 hg => ?_⟩
  obtain ⟨matrix_linear_eq_lem_4104, -⟩ := hC F Ω R artinGaloisDef_1580 ge r ψ bi _ L ι h_eq_hyp_3574
  choose α β hα cα hβ using combinatorics_graph_exists_lem_4 (F := F) hP hC artinGaloisDef_1580 ge bi pj h_eq_hyp_3574
  choose l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 using fun l => hT (Φ F ψ ι) L (β l) (α l) (hβ l)
  have top : ∀ l, adjoin (Φ F ψ ι) {(α l : B →+* L) θ} = ⊤ := fun l => gen hC artinGaloisDef_1580 ge bi hs h_eq_hyp_3574 l _ fun i a =>
    (congrArg (· ∈ adjoin (Φ F ψ ι) {(α l : B →+* L) θ}) (hα l i a)).mp (l1 l (j i a))
  have mvpolyPolyDef_710 := combinatorics_graph_prop_of_poly_lem_2 (top (.inl ⟨0, pos⟩)) (sqrtNormIntegralDef _) (core_arithmetic_le_lem_1308 _)
  obtain ⟨x, hx⟩ : ∃ x : Equiv.Perm (((Fin (C * m + m) ⊕ Fin (c * C + c)) × Fin s) × Fin r) → Φ F ψ ι, ∀ π, algebraMap _ L (x π) = matrix_linear_le_of_matrix_lem_2 ψ (ι ∘ π) / matrix_linear_le_of_matrix_lem_2 ψ ι :=
    ⟨fun π => ⟨matrix_linear_le_of_matrix_lem_2 ψ (ι ∘ π) / matrix_linear_le_of_matrix_lem_2 ψ ι, subset_adjoin _ _ ⟨π, rfl⟩⟩, fun _ => rfl⟩
  have coreArithmeticDef_1672 : adjoin F (range x) = ⊤ := artin_galois_eq_lem_322 (E := Φ F ψ ι) rfl x (range_subset_iff.2 fun π => ⟨π, hx π⟩)
  have MatrixLinearNs1222 : g • matrix_linear_le_of_matrix_lem_2 ψ ι ≠ 0 := smul_ne_zero matrixLinearDef_936 matrix_linear_eq_lem_4104
  have CoreArithmeticNs3954 : (g • matrix_linear_le_of_matrix_lem_2 ψ ι) ^ C * (∏ l, α l f) * (g • matrix_linear_le_of_matrix_lem_2 ψ ι) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ MatrixLinearNs1222) (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero (α l)).2 linear_recurrence_eq_lem_96)) MatrixLinearNs1222
  have measurableDef_2 : ∀ l, ∃ (θ : L) (χ : Polynomial (Φ F ψ ι)), adjoin (Φ F ψ ι) {θ} = ⊤ ∧ ∀ O, Over F O → (∀ a : T, algebraMap _ L (β l a) ∈ O) → SchemesCurvesNs856 O θ χ :=
    fun l => ⟨_, _, top l, fun O _ h => ⟨sqrtNormIntegralDef l, core_arithmetic_le_lem_1308 l, (core_arithmetic_le_lem_2090 l O).2 h⟩⟩
  refine ⟨hD F (Φ F ψ ι) L σ T _ z D x _ (fun l a => β (.inl l) a) _ polynomial_rings_iff_lem_218 (core_arithmetic_eq_lem_14466 coreArithmeticDef_1672) mvpolyPolyDef_710 pos CoreArithmeticNs3954 (fun l => measurableDef_2 (.inl l)) fun O o => ?_, mvpolyPolyDef_710⟩
  have h0 : ∀ π : Equiv.Perm _, ArtinGaloisNs1958 D O m (g • matrix_linear_le_of_matrix_lem_2 ψ ι * (matrix_linear_le_of_matrix_lem_2 ψ (ι ∘ π) / matrix_linear_le_of_matrix_lem_2 ψ ι)) (ht (algebraMap Ω L ∘ b) O ^ c) := fun π => by
    rw [smul_mul_assoc, mul_div_cancel₀ _ matrix_linear_eq_lem_4104]
    exact hg π O o
  have h1 : ArtinGaloisNs1958 D O m (g • matrix_linear_le_of_matrix_lem_2 ψ ι) (ht (algebraMap Ω L ∘ b) O ^ c) := by
    have := hg 1 O o
    rwa [Equiv.Perm.coe_one, Function.comp_id] at this
  exact tac_step_4 o.2 α _ (algebraMap _ L ∘ x) _ (fun l => algebraMap _ L ∘ fun a : T => β l a) (fun l a => hβ l a) hf hw h1
    (fun π => by rw [Function.comp_apply, hx]; exact h0 π) (fun π => by rw [card_prod_le_lem_40 α hα π]; exact h0 _) fun l => val_iff_lem_104 (artin_galois_le_lem_100 _ _) fun i =>
      (congrArg O.valuation (cα l (b i))).ge.trans ((core_arithmetic_le_lem_2090 l O).1 _ (artin_galois_le_lem_100 _ O) (val_le_lem_190 (algebraMap _ L ∘ fun a : T => β l a) O) i)

theorem combinatorics_graph_eq_lem_5914 : UniformBounds.IsPolynomialRingsEqPred1350 := by
  intro hF _ hR hP hD hN hC hU hB Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_hyp_28236 tb polynomial_rings_iff_lem_218 ge gt
  classical
  have := submoduleDef_248 ArtinGaloisStruct462 Ω
  obtain ⟨m, hm, c, l, r, b, ψ, bi, hb⟩ := hB Ω R τ κ t y D h_step_hyp_28236 tb polynomial_rings_iff_lem_218 ge gt
  let p : Set τ → Prop := fun A => ∀ (Λ : Type) [Fintype Λ], IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R (Λ × Fin r) fun L _ _ _ _ ι => AlgebraicIndepOn (Φ ArtinGaloisStruct462 ψ ι) (algebraMap Ω L ∘ t) A
  obtain ⟨A, -, IsMatrixLinearLePred76⟩ := Finite.exists_le_maximal (p := p) (a := ∅) fun Λ _ L _ _ _ _ ι _ => algebraicIndependent_empty_type
  obtain ⟨F, n, s, e, hs, top, MatrixLinearStruct224, h_step_hyp_63204⟩ := core_arithmetic_prop_lem_2 tb A
  have := submoduleDef_248 ArtinGaloisStruct462 F
  have artinGaloisDef_970 : ∀ (L : Type) [Field L] [Algebra Ω L], ∀ i ∈ A, algebraMap Ω L (t i) ∈ range (algebraMap F L) := fun L _ _ i hi =>
    ⟨s (e.symm ⟨i, hi⟩), congrArg (algebraMap Ω L) ((hs _).trans (by rw [e.apply_symm_apply]))⟩
  have finrank_submodule_exists_of_card_zmod_lem : ∀ (L : Type) [Field L] [Algebra Ω L] (E : IntermediateField F L), ∀ i ∈ A, IsAlgebraic E (algebraMap Ω L (t i)) := fun L _ _ E i hi => by
    obtain ⟨a, ha⟩ := artinGaloisDef_970 L i hi
    exact artin_galois_subset_lem_58 (ha ▸ E.algebraMap_mem a)
  have ev : ∀ i, ∃ s₀, ∀ s ≥ s₀, ∀ (L : Type) [Field L] [Algebra Ω L] (ι : Fin s × Fin r → R →ₐ[Ω] L), MatrixLinearDefsNs2 ι → IsAlgebraic (Φ F ψ ι) (algebraMap Ω L (t i)) := fun i => by
    by_cases hi : i ∈ A
    · exact ⟨0, fun s _ L _ _ ι _ => finrank_submodule_exists_of_card_zmod_lem L _ i hi⟩
    by_contra q
    refine hi (IsMatrixLinearLePred76.2 (y := insert i A) (fun Λ _ L _ _ _ _ ι h_eq_hyp_3574 => by_contra fun nd => q ⟨Fintype.card Λ, fun s hs L' _ _ ι' h_step_hyp_57486 => ?_⟩) (subset_insert _ _) (mem_insert _ _))
    obtain ⟨ε⟩ : Nonempty (Λ × Fin r ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin s]; exact Nat.mul_le_mul_right _ hs)
    obtain ⟨-, -, -, -, -, -, contDef_4⟩ := hP.2 Ω R polynomial_rings_iff_lem_218.fg ge L _ ι h_eq_hyp_3574
    obtain ⟨α, hα⟩ := contDef_4 L' _ ι' ε h_step_hyp_57486
    obtain ⟨-, le, -⟩ := hC F Ω R polynomial_rings_iff_lem_218.fg ge r ψ bi (Fin s) L' ι' h_step_hyp_57486
    have n1 : IsAlgebraic (adjoin (Φ ArtinGaloisStruct462 ψ ι) ((algebraMap Ω L ∘ t) '' A)) (algebraMap Ω L (t i)) :=
      isAlgebraic_adjoin_iff.2 (by_contra fun h => nd ((AlgebraicIndepOn.insert_iff hi).2 ⟨IsMatrixLinearLePred76.1 Λ L ι h_eq_hyp_3574, h⟩))
    have a1 : ∀ a : Φ ArtinGaloisStruct462 ψ ι, IsAlgebraic (Φ F ψ ι') ((α : L →+* L') (algebraMap _ L a)) := fun a =>
      artin_galois_subset_lem_58 (le Λ ε (combinatorics_graph_le_lem_1726 ψ (α.restrictScalars F) (j' := ι' ∘ ε) hα a (combinatorics_graph_le_lem_3150 ψ F ι a a.2)))
    have a2 : ∀ a ∈ (algebraMap Ω L ∘ t) '' A, IsAlgebraic (Φ F ψ ι') ((α : L →+* L') a) := by
      rintro _ ⟨i', h, rfl⟩
      exact (congrArg (IsAlgebraic (Φ F ψ ι')) (α.commutes (t i'))).mpr (finrank_submodule_exists_of_card_zmod_lem L' _ i' h)
    exact (congrArg (IsAlgebraic (Φ F ψ ι')) (α.commutes (t i))).mp (artin_galois_prop_lem_878 (α : L →+* L') a1 a2 n1)
  choose s₀ h₀ using ev
  obtain ⟨s₁, h₁⟩ := hU F Ω R polynomial_rings_iff_lem_218.fg ge r ψ bi gt
  obtain ⟨N, h4, h5, core_arithmetic_eq_lem_23628⟩ : ∃ N, 4 ≤ N ∧ s₁ ≤ N ∧ ∀ i, s₀ i ≤ N :=
    ⟨4 + s₁ + Finset.univ.sup s₀, by omega, by omega, fun i => (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨B, _, _, j, pj⟩ := hP.1 Ω R polynomial_rings_iff_lem_218.fg (Fin N × Fin r)
  have al : Algebra.IsAlgebraic (Φ F ψ j) B := by
    have a1 : ∀ d : ArtinGaloisStruct462, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (algebraMap ArtinGaloisStruct462 Ω d)) := fun d => artin_galois_subset_lem_58 ((Φ F ψ j).algebraMap_mem (algebraMap ArtinGaloisStruct462 F d))
    have a2 : ∀ a ∈ range t, IsAlgebraic (Φ F ψ j) (algebraMap Ω B a) := forall_mem_range.2 fun i => h₀ i N (core_arithmetic_eq_lem_23628 i) B j pj
    have a3 : ∀ a : Ω, IsAlgebraic (Φ F ψ j) (RingHom.id B (algebraMap Ω B a)) := fun a => artin_galois_prop_lem_878 (algebraMap Ω B) a1 a2 (tb.isAlgebraic_field.isAlgebraic a)
    have polynomial_rings_le_lem_1128 : Algebra.IsAlgebraic (adjoin Ω (Φ F ψ j : Set B)) B := h₁ N h5 B j pj
    exact ⟨fun x => artin_galois_prop_lem_878 (RingHom.id B) a3 (fun x hx => artin_galois_subset_lem_58 hx) (polynomial_rings_le_lem_1128.isAlgebraic x)⟩
  obtain ⟨M, M', hM, mvpolyPolySumDef_62⟩ := ideal_exists_of_prime_lem hP hD hC (ArtinGaloisNs.top F h_step_hyp_28236) polynomial_rings_iff_lem_218.fg ge bi c hm b h4 j pj al
  obtain ⟨g, matrixLinearDef_936, hg⟩ := hb ((Fin M ⊕ Fin M') × Fin N)
  refine ⟨Fintype.card (((Fin M ⊕ Fin M') × Fin N) × Fin r), Fintype.card_pos_iff.2 ⟨((.inl ⟨0, hM⟩, ⟨0, by omega⟩), ⟨0, bi.1⟩)⟩, fun L _ _ _ _ ι₀ p₀ => ?_⟩
  obtain ⟨ι, h_eq_hyp_3574⟩ : ∃ ι : ((Fin M ⊕ Fin M') × Fin N) × Fin r → R →ₐ[Ω] L, MatrixLinearDefsNs2 ι := ⟨_, combinatorics_graph_eq_lem_2544 p₀ (Fintype.equivFin _)⟩
  obtain ⟨fL, -, -, h_step_hyp_60490, -⟩ := hP.2 Ω R polynomial_rings_iff_lem_218.fg ge L _ ι h_eq_hyp_3574
  have mvpolyPolyProdDef_12 : ArtinGaloisNs ArtinGaloisStruct462 L := ArtinGaloisNs.trans h_step_hyp_28236 fL
  obtain ⟨D', h_step_hyp_38776, -⟩ := (hF F L (ArtinGaloisNs.top F mvpolyPolyProdDef_12) _ (Z (fun i : ↥Aᶜ => t i) y ι) (artin_galois_prop_lem_1352 h_step_hyp_63204 (h_step_hyp_60490 κ y polynomial_rings_iff_lem_218.tb))).1
  obtain ⟨g1, g2⟩ := mvpolyPolySumDef_62 L ι h_eq_hyp_3574 _ _ D' g matrixLinearDef_936 h_step_hyp_38776 fun π O o => by
    obtain ⟨-, -, -, h_eq_hyp_5042, -⟩ := hP.2 Ω R polynomial_rings_iff_lem_218.fg ge L _ (ι ∘ π) (combinatorics_graph_eq_lem_2544 h_eq_hyp_3574 π)
    obtain ⟨D₁, f₁, -⟩ := (hF ArtinGaloisStruct462 L mvpolyPolyProdDef_12 _ (Z t y (ι ∘ π)) (artin_galois_prop_lem_1352 tb (h_eq_hyp_5042 κ y polynomial_rings_iff_lem_218.tb))).1
    let ε := (Function.Embedding.subtype (· ∈ Aᶜ)).sumMap (π.symm.toEmbedding.prodMap (Function.Embedding.refl κ))
    have e1 : Z t y (ι ∘ π) ∘ ε = Z (fun i : ↥Aᶜ => t i) y ι := funext (by
      rintro (i | ⟨q, a⟩)
      · rfl
      · exact congrArg (fun q => ι q (y a)) (π.apply_symm_apply q))
    have e2 : ∀ i ∉ range ε, Z t y (ι ∘ π) i ∈ range (algebraMap F L) := by
      rintro (i | ⟨q, a⟩) h
      · exact artinGaloisDef_970 L i (by_contra fun hi => h ⟨.inl ⟨i, hi⟩, rfl⟩)
      · exact (h ⟨.inr (π q, a), congrArg (fun q => Sum.inr (q, a)) (π.symm_apply_apply q)⟩).elim
    exact ((hR ArtinGaloisStruct462 F L _ _ _ D₁ D' ε f₁ (by rw [e1]; exact h_step_hyp_38776) e2).2 O o _ _ _).1 (hg L _ (combinatorics_graph_eq_lem_2544 h_eq_hyp_3574 π) D₁ f₁ O o.ideal_prime_eq_zero_lem)
  have polynomial_rings_eq_lem_3548 : AlgebraicIndependent (Φ ArtinGaloisStruct462 ψ ι) (algebraMap F L ∘ s) := by
    have := AlgebraicIndependent.comp (IsMatrixLinearLePred76.1 _ L ι h_eq_hyp_3574) e e.injective
    rwa [show algebraMap F L ∘ s = _ from funext fun i => congrArg (algebraMap Ω L) (hs i)]
  obtain ⟨φ, h_mvpoly_poly_hyp_26, h_mem_hyp_3796⟩ := ncard_supp_eq_zero_of_lin_indep_lem (W := Φ ArtinGaloisStruct462 ψ ι) (E := Φ F ψ ι) rfl rfl MatrixLinearStruct224 polynomial_rings_eq_lem_3548
  refine ⟨Φ ArtinGaloisStruct462 ψ ι, hN ArtinGaloisStruct462 F (Φ F ψ ι) (Φ ArtinGaloisStruct462 ψ ι) φ n s MatrixLinearStruct224.1 top (artin_galois_eq_lem_3732 (E := Φ ArtinGaloisStruct462 ψ ι) rfl) ⟨h_mvpoly_poly_hyp_26, h_mem_hyp_3796⟩ g1, ⟨fun x => ?_⟩⟩
  have a1 : ∀ a : F, IsAlgebraic (adjoin Ω (Φ ArtinGaloisStruct462 ψ ι : Set L)) (RingHom.id L (algebraMap F L a)) := fun a => artin_galois_subset_lem_58 (IntermediateField.algebraMap_mem _ (a : Ω))
  have a2 : ∀ a ∈ range fun π : Equiv.Perm _ => matrix_linear_le_of_matrix_lem_2 ψ (ι ∘ π) / matrix_linear_le_of_matrix_lem_2 ψ ι, IsAlgebraic (adjoin Ω (Φ ArtinGaloisStruct462 ψ ι : Set L)) (RingHom.id L a) :=
    fun a h => artin_galois_subset_lem_58 (subset_adjoin Ω _ (subset_adjoin ArtinGaloisStruct462 _ h))
  exact artin_galois_prop_lem_878 (RingHom.id L) a1 a2 (g2.isAlgebraic x)
end UniformBounds.CombinatoricsGraphNs268
