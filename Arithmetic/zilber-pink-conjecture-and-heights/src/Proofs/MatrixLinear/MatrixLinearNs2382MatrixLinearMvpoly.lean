import Proofs.MatrixLinear.MatrixLinearNs642CoeffAbsEq
import Proofs.MatrixLinear.TopMatrixEq772
import Proofs.MatrixLinear.MatrixLinearNs2598CardExists116

set_option autoImplicit false
namespace MatrixLinearNs642.MatrixLinearNs2382
open Matrix CoreArithmeticNs192 CoreArithmeticNs192.ConvexMeasureNs1588 CoreArithmeticNs192.CoreArithmeticNs2082 CoreArithmeticNs192.Top Set
open MatrixLinearNs2372 hiding Closed2 Subvariety chains_2 dim defect Optimal IsAbsEqPred30 AtypFinite forms WittSubspaceNs904 IsForm ComplexAnalyticNs154
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g} {j : G → ArtinGaloisNs1088 g → ℂ} {ν : ArtinGaloisNs1088 g → ℝ}

theorem matrix_linear_prop_of_mvpoly_poly_lem_2 (l1 : coefficientNorm) (D : ArtinGaloisNs2300 𝔥 a j ν) (γ : G) (𝔨 : Lie g) (le : 𝔨 ≤ 𝔥) : ∃ h_step_hyp_25170 ≤ 𝔥, a γ '' IsAbsExistsPred6 𝔨 = IsAbsExistsPred6 h_step_hyp_25170 := by
  obtain ⟨φ, ψ, h1, h3⟩ := D.rat γ
  have h2 : ∀ τ ∈ IsAbsExistsPred6 𝔥, ∀ Y, IsSubmoduleEqPred8 τ Y → IsSubmoduleEqPred8 (a γ τ) (ψ Y) := fun τ h Y c =>
    (((l1 g).1 _ ((D.mul τ h).2 γ).1.1).2.2.2.2 _).2 (by rw [h3 τ h, (((l1 g).1 τ h.1).2.2.2.2 Y).1 c])
  have mp : ∀ U V : Set (AbelianHeightsNs14 g ℚ), U ⊆ 𝔥 → (∀ B, B ∈ V ↔ ∃ A : 𝔥, A.1 ∈ U ∧ (φ A).1 = B) →
      (submoduleDef_216 U).map ψ = submoduleDef_216 V := fun U V s h => by
    rw [submoduleDef_216, submoduleDef_216, Submodule.map_span]; congr 1; ext Y
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨_, (h _).2 ⟨⟨A, s hA⟩, hA, rfl⟩, (h1 ⟨A, s hA⟩).symm⟩
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨A, hA, rfl⟩ := (h B).1 hB
      exact ⟨_, ⟨A, hA, rfl⟩, h1 A⟩
  have mono : ∀ 𝔩 : Lie g, 𝔩 ≤ 𝔥 → submoduleDef_216 (𝔩 : Set (AbelianHeightsNs14 g ℚ)) ≤ submoduleDef_216 𝔥 := fun 𝔩 h =>
    Submodule.span_mono (Set.image_mono h)
  let h_step_hyp_25170 : Lie g := ((𝔨.comap 𝔥.incl).map φ.toLieHom).map 𝔥.incl
  have le' : h_step_hyp_25170 ≤ 𝔥 := by rintro _ ⟨A, -, rfl⟩; exact A.2
  have m1 := mp 𝔨 h_step_hyp_25170 le fun B => ⟨by rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨A, hA, rfl⟩,
    by rintro ⟨A, hA, rfl⟩; exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩⟩
  have log_sum_prod_exists_lem := mp 𝔥 𝔥 subset_rfl fun B => ⟨fun h => ⟨φ.symm ⟨B, h⟩, (φ.symm ⟨B, h⟩).2, by simp⟩,
    by rintro ⟨A, -, rfl⟩; exact (φ A).2⟩
  have inj : Function.Injective (ψ.restrict (p := submoduleDef_216 𝔥) (q := submoduleDef_216 𝔥) fun Y h => log_sum_prod_exists_lem.le ⟨Y, h, rfl⟩) :=
    LinearMap.injective_iff_surjective.2 fun Y => by
      obtain ⟨Z, IsConvexMeasureExistsPred82, e⟩ := log_sum_prod_exists_lem.ge Y.2
      exact ⟨⟨Z, IsConvexMeasureExistsPred82⟩, Subtype.ext e⟩
  refine ⟨h_step_hyp_25170, le', Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨τ, ⟨hτ, Y, hY, c⟩, rfl⟩
    have m : τ ∈ IsAbsExistsPred6 𝔥 := ⟨hτ, Y, mono _ le hY, c⟩
    exact ⟨((D.mul τ m).2 γ).1.1, ψ Y, m1.le ⟨Y, hY, rfl⟩, h2 τ m Y c⟩
  · rintro τ ⟨hτ, Y, hY, c⟩
    obtain ⟨e1, e2⟩ := D.mul τ ⟨hτ, Y, mono _ le' hY, c⟩
    obtain ⟨m, matrix_linear_eq_lem_9940⟩ := e2 γ⁻¹
    have e : a γ (a γ⁻¹ τ) = τ := by rw [← (matrix_linear_eq_lem_9940 γ).1, mul_inv_cancel, e1]
    obtain ⟨Z, IsConvexMeasureExistsPred82, rfl⟩ := m1.ge hY
    obtain ⟨Z', hZ', c'⟩ := m.2
    have c2 := h2 _ m Z' c'
    rw [e] at c2
    have u := ((l1 g).1 τ hτ).2.2.2.2
    have : (⟨Z', hZ'⟩ : submoduleDef_216 (𝔥 : Set (AbelianHeightsNs14 g ℚ))) = ⟨Z, mono _ le IsConvexMeasureExistsPred82⟩ :=
      inj (Subtype.ext (((u _).1 c2).trans ((u _).1 c).symm))
    obtain rfl : Z' = Z := congrArg Subtype.val this
    exact ⟨_, ⟨m.1, Z', IsConvexMeasureExistsPred82, c'⟩, e⟩

theorem matrix_linear_mem_lem_162 (D : ArtinGaloisNs2300 𝔥 a j ν) (γ : G) {f : ArtinGaloisNs1088 g → ℂ} (h : f ∈ IsNormAbsExistsPred8 𝔥) : (fun τ => f (a γ τ)) ∈ IsNormAbsExistsPred8 𝔥 := by
  obtain ⟨h1, C, n, h2⟩ := h
  obtain ⟨-, ψ, -, h3⟩ := D.rat γ
  obtain ⟨C', h4⟩ := MatrixLinearNs2598.artin_galois_le_lem_1308 ψ
  refine ⟨DifferentiableOn.comp (f := fun (τ : Fin g → Fin g → ℂ) p q => a γ (Matrix.of τ) p q) h1
    (differentiableOn_pi.2 fun p => differentiableOn_pi.2 fun q => (D.artin_galois_prop_lem_1672 γ).2 p q) fun τ hτ => ((D.mul _ hτ).2 γ).1,
    |C| * C' ^ n, n, fun τ hτ => (h2 _ ((D.mul τ hτ).2 γ).1).trans ?_⟩
  have core_arithmetic_eq_lem_23628 : 0 ≤ coeff_abs_eq_zero_lem (a γ τ) := add_nonneg zero_le_one (MatrixLinearNs2598.matrix_linear_exists_lem_196 _)
  have h7 : coeff_abs_eq_zero_lem (a γ τ) ≤ C' * coeff_abs_eq_zero_lem τ := by rw [coeff_abs_eq_zero_lem, h3 τ hτ]; exact h4 _
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ core_arithmetic_eq_lem_23628 h7 n) (pow_nonneg core_arithmetic_eq_lem_23628 n) (abs_nonneg C)

theorem polynomial_rings_mem_lem_534 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (polynomial_rings_not_lem_24 : F.ArtinGaloisNs32) (q : F.AbsStruct64) : IsArtinGaloisEqPred972 := by
  intro matrix_linear_eq_lem_5780 matrix_linear_eq_lem_7418 artin_galois_mem_lem_526 g 𝔥 G _ a j ν d deriv_norm_integral_le_lem_2 τ hτ
  have am := fun γ x hx => ((d.mul x hx).2 γ).1
  have mu := fun δ γ x hx => (((d.mul x hx).2 γ).2 δ).1
  have core_arithmetic_le_lem_4728 : ∀ γ, ∀ x ∈ IsAbsExistsPred6 𝔥, a γ⁻¹ (a γ x) = x := fun γ x h => by rw [← mu _ _ x h, inv_mul_cancel, (d.mul x h).1]
  have core_arithmetic_le_lem_2850 : ∀ γ, ∀ x ∈ IsAbsExistsPred6 𝔥, a γ (a γ⁻¹ x) = x := fun γ x h => by rw [← mu _ _ x h, mul_inv_cancel, (d.mul x h).1]
  obtain ⟨d0, zmod_exists_lem_22⟩ := matrix_linear_eq_lem_7418 g 𝔥 τ ⟨hτ.1, d.sp, hτ.2.elim fun Y u => (((l1 g).1 τ hτ.1).2.2.2.2 Y).1 u.2 ▸ u.1⟩
  obtain ⟨G₁, f1, matrix_linear_prop_lem_2132, up⟩ : ∃ G₁ : Subgroup G, G₁.FiniteIndex ∧ G₁.Normal ∧
      ∀ γ ∈ G₁, ∃ δ ∈ PolynomialRingsNs300 𝔥, ∀ x ∈ IsAbsExistsPred6 𝔥, a γ x = arithmeticAction δ.1 x :=
    d.up.elim fun G₀ ⟨_, u⟩ => ⟨G₀.normalCore, inferInstance, inferInstance, fun γ h => u γ (G₀.normalCore_le h)⟩
  have core_arithmetic_iff_lem_206 : ∀ γ (δ : IsMultiplicativeSpectrumPoint g), (∀ x ∈ IsAbsExistsPred6 𝔥, a γ x = arithmeticAction δ.1 x) → ∀ x ∈ IsAbsExistsPred6 𝔥, a γ⁻¹ x = arithmeticAction (δ⁻¹).1 x :=
    fun γ δ h x hx => by rw [← matrix_linear_eq_lem_4446 sqrtNormIntegralDef δ (am γ⁻¹ x hx).1, ← h _ (am γ⁻¹ x hx), core_arithmetic_le_lem_2850 γ x hx]
  have artin_galois_le_lem_818 : ∀ γ γ' (δ δ' : IsMultiplicativeSpectrumPoint g), (∀ x ∈ IsAbsExistsPred6 𝔥, a γ x = arithmeticAction δ.1 x) → (∀ x ∈ IsAbsExistsPred6 𝔥, a γ' x = arithmeticAction δ'.1 x) →
      ∀ x ∈ IsAbsExistsPred6 𝔥, a (γ * γ') x = arithmeticAction (δ * δ').1 x := fun γ γ' δ δ' h h' x hx => by
    rw [mu _ _ x hx, polynomial_rings_eq_lem_878 sqrtNormIntegralDef _ _ hx.1, h _ (am γ' x hx), h' x hx]
  let Γ : Subgroup (PolynomialRingsNs300 𝔥) :=
    { carrier := {δ | ∃ γ ∈ G₁, ∀ x ∈ IsAbsExistsPred6 𝔥, a γ x = arithmeticAction δ.1.1 x}
      one_mem' := ⟨1, one_mem _, fun x h => (d.mul x h).1.trans (polynomial_rings_mem_lem_82 sqrtNormIntegralDef x).symm⟩
      mul_mem' := fun ⟨γ, u, v⟩ ⟨γ', u', v'⟩ => ⟨γ * γ', mul_mem u u', artin_galois_le_lem_818 _ _ _ _ v v'⟩
      inv_mem' := fun ⟨γ, u, v⟩ => ⟨γ⁻¹, inv_mem u, core_arithmetic_iff_lem_206 _ _ v⟩ }
  have h_eq_hyp_7650 : Γ.FiniteIndex := by
    obtain ⟨Λ, h_eq_hyp_7352, h⟩ := deriv_norm_integral_le_lem_2
    choose c hc using fun δ : Λ => h δ δ.2
    have : Finite (Λ ⧸ Γ.subgroupOf Λ) := Finite.of_injective (fun y => (QuotientGroup.mk (c y.out) : G ⧸ G₁)) fun y y' e => by
      rw [← y.out_eq', ← y'.out_eq']
      exact QuotientGroup.eq.2 ⟨_, QuotientGroup.eq.1 e, artin_galois_le_lem_818 _ _ _ _ (core_arithmetic_iff_lem_206 _ _ (hc _)) (hc _)⟩
    have h1 : (Γ ⊓ Λ).index ≠ 0 := by
      rw [← Subgroup.relIndex_mul_index (inf_le_right : Γ ⊓ Λ ≤ Λ), Subgroup.inf_relIndex_right]
      exact mul_ne_zero Subgroup.index_ne_zero_of_finite h_eq_hyp_7352.1
    exact ⟨fun e => h1 (Nat.eq_zero_of_zero_dvd (e ▸ Subgroup.index_dvd_of_le inf_le_left))⟩
  have st : ∀ E ⊆ IsAbsExistsPred6 𝔥, IsAbsExistsPred10 (fun δ : PolynomialRingsNs300 𝔥 => arithmeticAction δ.1.1) Γ E = IsAbsExistsPred10 a G₁ E := fun E h => Subset.antisymm
    (fun _ ⟨_, ⟨γ, u, v⟩, x, w, e⟩ => ⟨γ, u, x, w, e.trans (v x (h w)).symm⟩) fun _ ⟨γ, u, x, w, e⟩ =>
      (up γ u).elim fun δ v => ⟨⟨δ, v.1⟩, ⟨γ, u, v.2⟩, x, w, e.trans (v.2 x (h w))⟩
  have matrixLinearDef_1370 : ∀ E ⊆ IsAbsExistsPred6 𝔥, IsAbsExistsPred10 a ⊤ (IsAbsExistsPred10 a G₁ E) = IsAbsExistsPred10 a ⊤ E := fun E h =>
    Subset.antisymm (fun _ ⟨γ, _, _, ⟨δ, _, x, u, e⟩, e'⟩ => ⟨γ * δ, trivial, x, u, by rw [mu _ _ x (h u), ← e, e']⟩)
      fun _ ⟨γ, _, x, u, e⟩ => ⟨γ, trivial, x, ⟨1, one_mem _, x, u, (d.mul x (h u)).1.symm⟩, e⟩
  have val_lt_lem_128 : ∀ γ, ∀ E ⊆ IsAbsExistsPred6 𝔥, a γ '' IsAbsExistsPred10 a G₁ E = IsAbsExistsPred10 a G₁ (a γ '' E) := fun γ E h => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
      exact ⟨_, matrix_linear_prop_lem_2132.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by rw [← mu _ _ x (h u), ← mu _ _ x (h u), inv_mul_cancel_right]⟩
    · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, matrix_linear_prop_lem_2132.conj_mem' s s1 γ, x, u, rfl⟩, by
        rw [← mu _ _ x (h u), ← mu _ _ x (h u), ← mul_assoc, mul_inv_cancel_left]⟩
  have cl : ∀ W, Closed2 (IsAbsExistsPred6 𝔥) (forms 𝔥 (fun δ : PolynomialRingsNs300 𝔥 => arithmeticAction δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 Γ) W ↔
      Closed2 (IsAbsExistsPred6 𝔥) (IsNormAbsExistsPred8 𝔥) W ∧ IsAbsExistsPred10 a G₁ W = W := fun W =>
    (zmod_exists_lem_22 Γ W).trans (and_congr_right fun h => by rw [st W (closed_iff_lem.1 h).1])
  obtain ⟨p1, p⟩ := artin_galois_mem_lem_526 g 𝔥 _ _ _ 1 d0 Γ h_eq_hyp_7650
  obtain ⟨⟨p2, -, matrix_linear_le_lem_512, core_arithmetic_ne_zero_lem_70, h_step_hyp_52808⟩, core_arithmetic_iff_lem_736, -⟩ := p τ hτ
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634⟩ := q _ G a ⊤ (IsAbsExistsPred6 𝔥) _ (IsNormAbsExistsPred14 𝔥 a j ν ⊤) _ (WittSubspaceNs904 𝔥 a ⊤) p1
    (fun x hx => ⟨(d.mul x hx).1, fun γ _ => ⟨am γ x hx, fun δ _ => mu δ γ x hx⟩⟩)
    (fun W h => by
      obtain ⟨h0, h3⟩ := (cl W).1 h
      obtain ⟨h1, h2⟩ := closed_iff_lem.1 h0
      refine ⟨(finite_range fun y : G ⧸ G₁ => a y.out '' W).subset ?_, fun γ _ => (cl _).2 ⟨closed_iff_lem.2
        ⟨fun _ ⟨x, u, e⟩ => e ▸ am γ x (h1 u), fun x u n => ?_⟩, by rw [← val_lt_lem_128 γ W h1, h3]⟩⟩
      · rintro _ ⟨γ, -, rfl⟩
        obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul G₁ γ
        refine ⟨(γ : G ⧸ G₁), ?_⟩
        simp only [hs]
        exact Subset.antisymm (fun _ ⟨x, u, e⟩ => ⟨_, h3.subset ⟨s, s.2, x, u, rfl⟩, (mu γ s x (h1 u)).symm.trans e⟩)
          fun _ ⟨x, u, e⟩ => ⟨_, h3.subset ⟨_, inv_mem s.2, x, u, rfl⟩,
            (mu _ _ x (h1 u)).symm.trans (by rw [mul_inv_cancel_right, e])⟩
      obtain ⟨f, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := h2 _ (am γ⁻¹ x u) fun v => n ⟨_, v, core_arithmetic_le_lem_2850 γ x u⟩
      refine ⟨_, matrix_linear_mem_lem_162 d γ⁻¹ u1, core_arithmetic_eq_lem_20322, ?_⟩
      rintro _ ⟨y, core_arithmetic_le_lem_1694, rfl⟩
      exact (congrArg f (core_arithmetic_le_lem_4728 γ y (h1 core_arithmetic_le_lem_1694))).trans (wittMvpolyPolyDef_84 y core_arithmetic_le_lem_1694))
    (fun W => (matrix_linear_eq_lem_5780 g 𝔥 G a j ν d ⊤ W).trans (and_congr_left fun e => ⟨fun h => (cl W).2 ⟨h, Subset.antisymm
      (fun _ ⟨γ, _, u⟩ => e.subset ⟨γ, trivial, u⟩) fun x u =>
        ⟨1, one_mem _, x, u, (d.mul x ((closed_iff_lem.1 h).1 u)).1.symm⟩⟩, fun h => ((cl W).1 h).1⟩))
    (by
      rintro _ ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, rfl⟩ γ -
      obtain ⟨h_step_hyp_25170, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_prop_of_mvpoly_poly_lem_2 l1 d γ 𝔨 linear_recurrence_eq_lem_486
      exact ⟨h_step_hyp_25170, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406 ▸ linear_recurrence_eq_lem_500.image _, by rw [st _ (artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486), st _ (artin_galois_eq_lem_3634 mvpoly_poly_eq_lem_1986), val_lt_lem_128 γ _ (artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486), polynomial_rings_eq_lem_4406]⟩)
    (fun S' => ⟨fun ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, e⟩ => ⟨_, ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, rfl⟩, by
      rw [st _ (artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486)]; exact e.trans (matrixLinearDef_1370 _ (artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486)).symm⟩, by
      rintro ⟨_, ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, rfl⟩, rfl⟩
      exact ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, by rw [st _ (artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486)]; exact matrixLinearDef_1370 _ (artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486)⟩⟩) ⟨matrix_linear_le_lem_512, h_step_hyp_52808⟩
  have hu : ∀ W, IsAbsExistsPred14 (fun p q => ∃ γ, q = a γ p) W = IsAbsExistsPred10 a ⊤ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, e⟩ => ⟨γ, trivial, x, u, e⟩, fun ⟨γ, _, x, u, e⟩ => ⟨x, u, γ, e⟩⟩
  refine ⟨⟨fun x hx => ?_, fun W h => (hu W).trans ((matrix_linear_eq_lem_5780 g 𝔥 G a j ν d ⊤ W).1 h).2, core_arithmetic_exists_lem_1208.1, ?_, core_arithmetic_exists_lem_1208.2⟩, polynomial_rings_eq_lem_2634 core_arithmetic_iff_lem_736,
    polynomial_rings_not_lem_24 _ _ _ _ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_1208 (polynomial_rings_eq_lem_2634 core_arithmetic_iff_lem_736)⟩
  · have s := singleton_subset_iff.2 hx
    have b := p2 x hx
    rw [show IsAbsExistsPred14 (fun p q => ∃ γ ∈ Γ, q = arithmeticAction γ.1.1 p) {x} = IsAbsExistsPred10 (fun δ : PolynomialRingsNs300 𝔥 => arithmeticAction δ.1.1) Γ {x} from Set.ext fun _ =>
      ⟨fun ⟨x, u, γ, v, e⟩ => ⟨γ, v, x, u, e⟩, fun ⟨γ, v, x, u, e⟩ => ⟨x, u, γ, v, e⟩⟩, st _ s] at b
    rw [hu, ← matrixLinearDef_1370 _ s]
    exact core_arithmetic_exists_lem_182 _ b
  · rw [show chains_2 _ _ _ = _ from matrix_linear_ne_zero_lem_334]
    exact core_arithmetic_ne_zero_lem_70

end MatrixLinearNs642.MatrixLinearNs2382
