import Proofs.ArtinGalois.UniformBoundsPolynomialRingsNs1928
import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.CoreArithmetic.MatrixLinearNs2412CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearNs2064
open Submodule Set Filter
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs718 MatrixLinearNs240 CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824 IsPolynomialRingsExistsPred102 MatrixLinearNs540 matrix_linear_eq_lem_536)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 matrix_linear_eq_lem_7804 matrix_linear_eq_lem_8648)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs2844 (abs_iff_lem_128 abs_prod_exists_lem)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs996 (submodule_prod_eventually_lem val_iff_lem_400 prod_eventually_of_submodule_lem prime_eventually_lem_2 submodule_val_prod_le_lem matrix_linear_mem_lem_1402)
open DynamicalSetting (ArtinGaloisStruct462)
theorem polynomial_rings_eq_lem_3886 {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] (h : ArtinGaloisNs ArtinGaloisStruct462 K) : PolynomialRingsNs1660 ArtinGaloisStruct462 K :=
  { submoduleDef_248 ArtinGaloisStruct462 K with
    fg := h
    reg := fun a p => IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem matrix_linear_exists_lem {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : ArtinGaloisNs1316 z D) : MatrixLinearNs718 z D :=
  ⟨h.dual, h.tb.1, h.fin, h.sum_exists_lem_6⟩
theorem mvpoly_poly_exists_of_ideal_prime_lem {S : Type} [CommSemiring S] (M B K : S) (m q A j : ℕ) : (M ^ (m + 1) * B ^ (q * (m + 2))) ^ j * (M ^ (1 + A * m) * K * B ^ (q * (m + 2) * A)) =
    B ^ (q * ((m + 2) * (j + A))) * (M ^ ((m + 1) * j + (1 + A * m)) * K) := by ring
section
variable {k Ω R L I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] (ι : I → R →ₐ[Ω] L)
abbrev pm (F : Submodule Ω R) : Submodule Ω L := ∏ i, F.map (ι i).toLinearMap
theorem submodule_abs_prod_exists_lem_2 (F K : Submodule Ω R) (n : ℕ) : pm ι (F ^ n * K) = pm ι F ^ n * pm ι K := by
  simp only [pm, Submodule.map_mul, Submodule.map_pow, Finset.prod_mul_distrib, Finset.prod_pow]
theorem abs_prod_exists_of_submodule_lem (F : Submodule Ω R) : pm ι F = span Ω {a | ∃ f : I → R, (∀ i, f i ∈ F) ∧ a = ∏ i, ι i (f i)} := by
  have : pm ι F = ∏ i, span Ω (ι i '' F) := Finset.prod_congr rfl fun i _ => (span_eq (F.map (ι i).toLinearMap)).symm
  rw [this, Submodule.prod_span]
  congr 1
  ext a
  rw [Set.mem_fintype_prod]
  refine ⟨fun ⟨f, p, e⟩ => ?_, fun ⟨f, p, e⟩ => ⟨_, fun i => ⟨_, p i, rfl⟩, e.symm⟩⟩
  choose c q r using p
  exact ⟨c, q, e.symm.trans (Finset.prod_congr rfl fun i _ => (r i).symm)⟩
variable [Algebra k Ω] [Algebra k L] [IsScalarTower k Ω L]
variable (k Ω L) in
def ex : Submodule k L →* Submodule Ω L where
  toFun A := span Ω A
  map_one' := by
    show span Ω ((1 : Submodule k L) : Set L) = 1
    rw [one_eq_span (R := k), span_span_of_tower, one_eq_span]
  map_mul' A B := by
    show span Ω ((A * B : Submodule k L) : Set L) = span Ω A * span Ω B
    rw [mul_eq_span_mul_set A B, span_span_of_tower, span_mul_span]
variable (Ω) in
theorem submodule_le_lem_154 (M K : Submodule k L) (n : ℕ) : span Ω ((M ^ n * K : Submodule k L) : Set L) = span Ω (M : Set L) ^ n * span Ω (K : Set L) :=
  ((ex k Ω L).map_mul _ _).trans (congrArg (· * ex k Ω L K) ((ex k Ω L).map_pow _ _))
theorem matrix_linear_prop_of_matrix_lem {τ : Type} (t : τ → Ω) {M 𝒦 : Submodule k L} {V K : Submodule Ω R} (hM : span Ω (M : Set L) ≤ pm ι V) (hK : span Ω (𝒦 : Set L) = pm ι K) {e n : ℕ} {g : L}
    (h : g ∈ span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ e * (M ^ n * 𝒦)) : g ∈ pm ι (V ^ n * K) := by
  have a : g ∈ span Ω _ := subset_span h
  have b : span Ω (insert 1 (range (algebraMap Ω L ∘ t))) ≤ 1 := span_le.2 (by
    rintro _ (rfl | ⟨a, rfl⟩)
    exacts [Submodule.one_le.1 le_rfl, Submodule.algebraMap_mem _])
  have c := mul_le_mul' (pow_le_pow_left' b e) (mul_le_mul' (pow_le_pow_left' hM n) hK.le)
  rw [one_pow, one_mul, ← submodule_abs_prod_exists_lem_2] at c
  refine c ?_
  have d := (submodule_le_lem_154 Ω _ _ e).le a
  rwa [span_span_of_tower, submodule_le_lem_154] at d
variable {A : ValuationSubring k} {B : ValuationSubring Ω} {S : ValuationSubring R} {T : ValuationSubring L}
variable (A B T) in
theorem absDef_436 [ArtinGaloisNs2824 A B] [ArtinGaloisNs2824 B T] [ArtinGaloisNs2824 A T] : IsScalarTower (PolynomialRingsNs1156 A) (PolynomialRingsNs1156 B) (PolynomialRingsNs1156 T) := .of_algebraMap_eq fun c => by
  obtain ⟨c, rfl⟩ := val_iff_lem_400 _ c
  rw [submodule_prod_eventually_lem, submodule_prod_eventually_lem, submodule_prod_eventually_lem, ← IsScalarTower.algebraMap_apply]
theorem convex_measure_eq_of_matrix_lem_88 [ArtinGaloisNs2824 B S] [ArtinGaloisNs2824 B T] {j : R →ₐ[Ω] L} {j' : PolynomialRingsNs1156 S →ₐ[PolynomialRingsNs1156 B] PolynomialRingsNs1156 T} (h : ∀ g, j' (matrixLinearDef_666 _ g) = matrixLinearDef_666 _ (j g)) (E : Submodule Ω R) :
    (IsPolynomialRingsExistsPred102 B S E).map j'.toLinearMap = IsPolynomialRingsExistsPred102 B T (E.map j.toLinearMap) := by
  rw [IsPolynomialRingsExistsPred102, IsPolynomialRingsExistsPred102, Submodule.map_span, Submodule.map_coe, image_image, image_image]
  exact congrArg _ (image_congr fun g _ => h g)
end
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra ArtinGaloisStruct462 Ω] [Algebra Ω R] [Algebra ArtinGaloisStruct462 R] [Algebra Ω L] [Algebra ArtinGaloisStruct462 L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] {W : CoreArithmeticNs2910 ArtinGaloisStruct462} {ι : I → R →ₐ[Ω] L}
theorem abs_prod_exists_of_submodule_lem_2 {p : ℕ} [ArtinGaloisNs2824 (W Ω p) (W R p)] [ArtinGaloisNs2824 (W Ω p) (W L p)] {ι' : I → PolynomialRingsNs1156 (W R p) →ₐ[PolynomialRingsNs1156 (W Ω p)] PolynomialRingsNs1156 (W L p)} (h : ∀ i g, ι' i (matrixLinearDef_666 _ g) = matrixLinearDef_666 _ (ι i g))
    (h' : ∀ i, ∀ g ∈ W R p, ι i g ∈ W L p) {V : Submodule Ω R} {F : Submodule (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p))} (l : F ≤ IsPolynomialRingsExistsPred102 _ _ V) :
    span (PolynomialRingsNs1156 (W Ω p)) {a | ∃ g : I → R, (∀ i, g i ∈ matrix_linear_eq_lem_78 W V p F) ∧ a = matrixLinearDef_666 (W L p) (∏ i, ι i (g i))} = pm ι' F := by
  rw [abs_prod_exists_of_submodule_lem]
  congr 1
  ext a
  refine ⟨fun ⟨g, q, e⟩ => ⟨fun i => matrixLinearDef_666 _ (g i), fun i => (q i).2.2, ?_⟩, fun ⟨f, q, e⟩ => ?_⟩
  · rw [e, abs_prod_exists_lem _ fun i => h' i _ (q i).2.1]
    exact Finset.prod_congr rfl fun i _ => (h i _).symm
  · choose g a1 a2 a3 using fun i => abs_iff_lem_128.1 (l (q i))
    refine ⟨g, fun i => ⟨a1 i, a2 i, show matrixLinearDef_666 _ (g i) ∈ F by rw [a3]; exact q i⟩, ?_⟩
    rw [e, abs_prod_exists_lem _ fun i => h' i _ (a2 i)]
    exact Finset.prod_congr rfl fun i _ => by rw [← h, a3]
variable [IsScalarTower ArtinGaloisStruct462 Ω R] [IsScalarTower ArtinGaloisStruct462 Ω L] [PolynomialRingsNs1660 ArtinGaloisStruct462 Ω] [PolynomialRingsNs1660 ArtinGaloisStruct462 R] [PolynomialRingsNs1660 ArtinGaloisStruct462 L]
variable (Ω R L) in
theorem artin_galois_eventually_lem_32 (hW : PolynomialRingsNs6 W) : ∀ᶠ p in CombinatoricsGraphNs812, Nonempty (ArtinGaloisNs2824 (W ArtinGaloisStruct462 p) (W Ω p)) ∧ Nonempty (ArtinGaloisNs2824 (W ArtinGaloisStruct462 p) (W R p)) ∧ Nonempty (ArtinGaloisNs2824 (W ArtinGaloisStruct462 p) (W L p)) ∧
    Nonempty (ArtinGaloisNs2824 (W Ω p) (W R p)) ∧ Nonempty (ArtinGaloisNs2824 (W Ω p) (W L p)) := by
  filter_upwards [(matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 Ω).1, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).1, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 L).1, (matrix_linear_eq_lem_7804 W hW Ω R).1, (matrix_linear_eq_lem_7804 W hW Ω L).1] with p a b c d e using ⟨a.1, b.1, c.1, d.1, e.1⟩
variable (ι) in
theorem hom (hW : PolynomialRingsNs6 W) : ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W Ω p) (W R p)] [ArtinGaloisNs2824 (W Ω p) (W L p)], ∃ ι' : I → PolynomialRingsNs1156 (W R p) →ₐ[PolynomialRingsNs1156 (W Ω p)] PolynomialRingsNs1156 (W L p),
    (∀ i g, ι' i (matrixLinearDef_666 _ g) = matrixLinearDef_666 _ (ι i g)) ∧ ∀ i, ∀ g ∈ W R p, ι i g ∈ W L p := by
  have hι : ∀ i, ∀ᶠ p in CombinatoricsGraphNs812, ∃ β, MatrixLinearNs540 (W R p) (W L p) (ι i : R →+* L) β := fun i => by
    letI := (ι i : R →+* L).toAlgebra
    have : IsScalarTower ArtinGaloisStruct462 R L := .of_algebraMap_eq fun c => (((ι i).restrictScalars ArtinGaloisStruct462).commutes c).symm
    exact (matrix_linear_eq_lem_7804 W hW R L).1.mono fun p h => h.1.elim fun o => ⟨o.β, o.mvpoly_poly_le_lem_86⟩
  filter_upwards [eventually_all.2 hι] with p hβ _ _
  choose β hβ using hβ
  exact ⟨fun i => ⟨β i, fun c => by
    obtain ⟨c, rfl⟩ := val_iff_lem_400 _ c
    rw [submodule_prod_eventually_lem, submodule_prod_eventually_lem]
    exact ((hβ i).2 _).trans (congrArg _ ((ι i).commutes c))⟩, fun i => (hβ i).2, fun i g m => ValuationSubring.mem_comap.1 ((hβ i).1.ge m)⟩
theorem artin_galois_eventually_of_submodule_lem (hW : PolynomialRingsNs6 W) {U : Submodule ArtinGaloisStruct462 L} (f : U.FG) (j : ℕ) : ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W ArtinGaloisStruct462 p) (W L p)], IsPolynomialRingsExistsPred102 (W ArtinGaloisStruct462 p) (W L p) (U ^ j) = IsPolynomialRingsExistsPred102 _ _ U ^ j := by
  filter_upwards [prod_eventually_of_submodule_lem matrix_linear_eq_lem_7804 hW (Finset.range j) fun _ => f] with p a _
  have := a
  rwa [Finset.prod_const, Finset.prod_const, Finset.card_range] at this
variable (Ω) in
theorem artin_galois_eventually_of_submodule_lem_2 (hW : PolynomialRingsNs6 W) {U : Submodule ArtinGaloisStruct462 L} (f : U.FG) : ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W ArtinGaloisStruct462 p) (W Ω p)] [ArtinGaloisNs2824 (W ArtinGaloisStruct462 p) (W L p)] [ArtinGaloisNs2824 (W Ω p) (W L p)],
    span (PolynomialRingsNs1156 (W Ω p)) (IsPolynomialRingsExistsPred102 (W ArtinGaloisStruct462 p) (W L p) U : Set (PolynomialRingsNs1156 (W L p))) = IsPolynomialRingsExistsPred102 _ _ (span Ω (U : Set L)) := by
  obtain ⟨s, rfl⟩ := f
  filter_upwards [(matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 L).2.2.1 s s.finite_toSet, (matrix_linear_eq_lem_7804 W hW Ω L).2.2.1 s s.finite_toSet] with p a b _ _ _
  have := absDef_436 (W ArtinGaloisStruct462 p) (W Ω p) (W L p)
  rw [a.1, span_span_of_tower, span_span_of_tower, b.1]
variable (ι) in
theorem artin_galois_eventually_of_submodule_lem_4 (hW : PolynomialRingsNs6 W) {V : Submodule Ω R} (f : V.FG) : ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W Ω p) (W R p)] [ArtinGaloisNs2824 (W Ω p) (W L p)] (ι' : I → PolynomialRingsNs1156 (W R p) →ₐ[PolynomialRingsNs1156 (W Ω p)] PolynomialRingsNs1156 (W L p)),
    (∀ i g, ι' i (matrixLinearDef_666 _ g) = matrixLinearDef_666 _ (ι i g)) → IsPolynomialRingsExistsPred102 (W Ω p) (W L p) (pm ι V) = pm ι' (IsPolynomialRingsExistsPred102 _ _ V) := by
  filter_upwards [prod_eventually_of_submodule_lem matrix_linear_eq_lem_7804 hW Finset.univ fun i => f.map (ι i).toLinearMap] with p a _ _ ι' h
  exact Eq.trans a (Finset.prod_congr rfl fun i _ => (convex_measure_eq_of_matrix_lem_88 (h i) V).symm)
theorem matrix_linear_le_lem_378 [DecidableEq I] (matrix_linear_eq_lem_10280 : IsSubmoduleCardProdMemPred) (hW : PolynomialRingsNs6 W) {t : τ → Ω} {y : κ → R} {D₀ D₁ D₂} (f₀ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) t D₀) (f₁ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Z t y ι) D₂) : ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W ArtinGaloisStruct462 p) (W Ω p)] [ArtinGaloisNs2824 (W ArtinGaloisStruct462 p) (W R p)] [ArtinGaloisNs2824 (W ArtinGaloisStruct462 p) (W L p)] [ArtinGaloisNs2824 (W Ω p) (W R p)] [ArtinGaloisNs2824 (W Ω p) (W L p)],
    (∃ C, MatrixLinearNs240 p (matrixLinearDef_666 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C) ∧ (∃ C', MatrixLinearNs240 p (matrixLinearDef_666 (W L p) ∘ Z t y ι) C') ∧ ∀ (ι' : I → PolynomialRingsNs1156 (W R p) →ₐ[PolynomialRingsNs1156 (W Ω p)] PolynomialRingsNs1156 (W L p)),
      (∀ i g, ι' i (matrixLinearDef_666 _ g) = matrixLinearDef_666 _ (ι i g)) → ∀ C C', MatrixLinearNs240 p (matrixLinearDef_666 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → MatrixLinearNs240 p (matrixLinearDef_666 (W L p) ∘ Z t y ι) C' →
        ∀ Θ F : Submodule (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p)), (∀ g ∈ Θ, C g ∈ F) → (∀ g ∈ pm ι' Θ, C' g ∈ pm ι' F) ∧ ∀ G : Submodule (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) (PolynomialRingsNs1156 (W L p)),
          CombinatoricsGraphNs888 p (matrixLinearDef_666 _ ∘ y) C Θ F → span (PolynomialRingsNs1156 (W Ω p)) (G : Set (PolynomialRingsNs1156 (W L p))) = pm ι' Θ → span (PolynomialRingsNs1156 (W Ω p)) (C' '' (span (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p))
            (insert 1 (range (algebraMap (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W L p)) ∘ matrixLinearDef_666 _ ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :)) = pm ι' F := by
  filter_upwards [(matrix_linear_eq_lem_8648 W hW Ω Ω).2 _ _ D₀ (matrix_linear_exists_lem f₀), (matrix_linear_eq_lem_8648 W hW R R).2 _ _ D₁ (matrix_linear_exists_lem f₁), (matrix_linear_eq_lem_8648 W hW L L).2 _ _ D₂ (matrix_linear_exists_lem f₂), (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 L).1, prime_eventually_lem_2] with p a b c o pp _ _ _ _ _
  obtain ⟨-, _, _⟩ := o
  obtain ⟨E₀, g₀, -⟩ := a
  obtain ⟨E₁, g₁, -⟩ := b
  obtain ⟨E₂, g₂, -⟩ := c
  refine ⟨matrix_linear_eq_lem_536 p (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) _ _ _ E₁ pp g₁, matrix_linear_eq_lem_536 p (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) _ _ _ E₂ pp g₂, fun ι' h C C' hC hC' Θ F cl => ?_⟩
  have e1 : matrixLinearDef_666 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p)) ∘ matrixLinearDef_666 _ ∘ t) (matrixLinearDef_666 _ ∘ y) := funext fun i => by
    rcases i with i | i
    exacts [(submodule_prod_eventually_lem _ _).symm, rfl]
  have e2 : matrixLinearDef_666 (W L p) ∘ Z t y ι = Z (matrixLinearDef_666 _ ∘ t) (matrixLinearDef_666 _ ∘ y) ι' := funext fun i => by
    rcases i with i | i
    exacts [(submodule_prod_eventually_lem _ _).symm, (h _ _).symm]
  have := absDef_436 (W ArtinGaloisStruct462 p) (W Ω p) (W R p)
  have := absDef_436 (W ArtinGaloisStruct462 p) (W Ω p) (W L p)
  rw [e1] at g₁ hC
  rw [e2] at hC'
  exact matrix_linear_eq_lem_10280 p (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p)) τ κ (matrixLinearDef_666 _ ∘ t) (matrixLinearDef_666 _ ∘ y) E₀ E₁ C pp g₀ g₁ hC Θ F cl (PolynomialRingsNs1156 (W L p)) I ι' C' hC'
end
end UniformBounds.MatrixLinearNs2064
