import Proofs.CoreArithmetic.DCoreArithmeticStruct316

noncomputable section
open MvPolynomial
namespace ProjectiveVarieties.K.CoreArithmeticNs3740
variable {N n d : ℕ} {A B J K : Type} [CommRing A] [CommRing B] [Field K]

theorem artinGaloisDef_1108 (ψ : A →+* B) (G : J → CombinatoricsGraphNs8 N A) : gen (complexAnalyticDef_134 ψ G) = (gen G).map (map ψ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]; rfl

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem matrix_linear_le_of_ideal_lem_42 [Algebra A K] [IsFractionRing A K] (I : Ideal (CombinatoricsGraphNs8 N A)) : IsAbsExistsPred10 (I.map (map (algebraMap A K))) ≤ (IsAbsExistsPred10 I).map (map (algebraMap A K)) := by
  intro f h
  obtain ⟨⟨g, a⟩, e⟩ := IsLocalization.surj ((nonZeroDivisors A).map (C (σ := Fin N))) f
  choose r hr using h
  choose b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun l => (IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors A).map (C (σ := Fin N))) (CombinatoricsGraphNs8 N K) I (X l ^ r l * g)).1 (by
    rw [map_mul, ← e, ← mul_assoc]
    exact Ideal.mul_mem_right _ _ (by simpa using hr l))
  refine (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units (CombinatoricsGraphNs8 N K) a)).1 (e ▸ (IsLocalization.algebraMap_mem_map_algebraMap_iff
    ((nonZeroDivisors A).map (C (σ := Fin N))) (CombinatoricsGraphNs8 N K) _ g).2 ⟨∏ l, b l, prod_mem fun l _ => mvpoly_poly_eq_lem_1986 l, fun l => ⟨r l, ?_⟩⟩)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l), mul_left_comm, mul_assoc]
  exact I.mul_mem_left _ (polynomial_rings_eq_lem_4406 l)

variable [Fintype J] (artin_galois_le_lem_2234 : IsIdealIffPred12) (gb : IsDerivSumIffPred) {G : J → CombinatoricsGraphNs8 N A} (matrix_linear_le_lem_2338 : SmoothCase.IsSmooth n (IsAbsExistsPred10 (gen G)))
include artin_galois_le_lem_2234 matrix_linear_le_lem_2338
theorem matrix_linear_eq_of_ideal_lem (ψ : A →+* B) : ∃ γ, WittSubspaceNs614 n 0 0 0 (gen (complexAnalyticDef_134 ψ G)) γ :=
  ⟨_, artinGaloisDef_1108 ψ G ▸ ((artin_galois_le_lem_2234 N A _).2.2.2.2.2.2 B ψ).2.2.1 n 0 0 0 (fun _ _ => 1) (((artin_galois_le_lem_2234 N A _).2.2.2.2.2.1 _ _ _ _ _).1 ⟨fun _ _ => by simpa using isHomogeneous_one (Fin N) A,
    fun k _ φ x a b => let ⟨w, q⟩ := matrix_linear_le_lem_2338.smooth k φ x a b; ⟨w, 1, q.1, q.2, one_ne_zero, by simp⟩⟩)⟩

theorem mvpoly_poly_ideal_eq_zero_lem_18 (ψ : A →+* K) (e : IsAbsExistsPred10 (gen (complexAnalyticDef_134 ψ G)) = (IsAbsExistsPred10 (gen G)).map (map ψ)) : (IsAbsExistsPred10 (gen (complexAnalyticDef_134 ψ G))).IsPrime ∧ ∀ l, X l ∉ IsAbsExistsPred10 (gen (complexAnalyticDef_134 ψ G)) := by
  obtain ⟨P, p, q, r⟩ := matrix_linear_le_lem_2338.integral K ψ
  rw [← e] at q
  obtain rfl : P = _ := (Ideal.ext q : P = IsAbsExistsPred10 _).trans (artin_galois_le_lem_2234 N K _).2.1
  exact ⟨p, fun l m => X_ne_zero l (r _ m (isHomogeneous_X K l))⟩

include gb
theorem artinGaloisDef_56 (ψ : A →+* B) (k : Type) [Field k] (φ : B →+* k) (x) (o : ArtinGaloisNs2186 (gen (complexAnalyticDef_134 ψ G)) φ x) : (∃ (ι : Fin (N - (n + 1)) → J) (κ : _),
    eval₂ φ x (mvpolyPolyMvpolyDef (complexAnalyticDef_134 ψ G) ι κ) ≠ 0) ∧ ∀ (ι : Fin (N - (n + 1) + 1) → J) (κ : _), eval₂ φ x (mvpolyPolyMvpolyDef (complexAnalyticDef_134 ψ G) ι κ) = 0 :=
  let ⟨_, c⟩ := matrix_linear_eq_of_ideal_lem artin_galois_le_lem_2234 matrix_linear_le_lem_2338 ψ
  let ⟨w, _, q⟩ := c.2 k φ x o.1 o.2
  ((((gb N B J _).1 k φ x).2 o).2 n w ⟨q.1, q.2.1⟩).2

theorem lin_indep_exists_lem [CharZero K] (ge : CoreArithmeticNs18) (ψ : A →+* K) (e : IsAbsExistsPred10 (gen (complexAnalyticDef_134 ψ G)) = (IsAbsExistsPred10 (gen G)).map (map ψ)) (h : ∀ j, (G j).IsHomogeneous d) :
    IsMatrixLinearExistsPred82 n d 0 0 (complexAnalyticDef_134 ψ G) := by
  refine ⟨fun j => (h j).map _, ge N _ K J _ (fun L _ φ x o => (artinGaloisDef_56 artin_galois_le_lem_2234 gb matrix_linear_le_lem_2338 ψ L φ x o).1) fun ι κ l => ?_, 0, matrix_linear_eq_of_ideal_lem artin_galois_le_lem_2234 matrix_linear_le_lem_2338 ψ⟩
  obtain ⟨p, r⟩ := mvpoly_poly_ideal_eq_zero_lem_18 artin_galois_le_lem_2234 matrix_linear_le_lem_2338 ψ e
  obtain ⟨j, z⟩ := (artin_galois_le_lem_2234 N K _).2.2.2.2.1 _ (fun L _ φ x o => (artinGaloisDef_56 artin_galois_le_lem_2234 gb matrix_linear_le_lem_2338 ψ L φ x o).2 ι κ) l
  exact (p.mem_or_mem (p.mem_of_pow_mem j ((artin_galois_le_lem_2234 N K _).1 z))).resolve_left (r l) l

omit artin_galois_le_lem_2234 gb matrix_linear_le_lem_2338 in
theorem complex_analytic_eq_lem_98 [IsNoetherianRing A] {I : Ideal (CombinatoricsGraphNs8 N A)} (h : ∀ f, f ∈ I ↔ IsSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) :
    ∃ s : Finset (CombinatoricsGraphNs8 N A), (∀ j : s, j.1.IsHomogeneous d) ∧ IsAbsExistsPred10 (gen (Subtype.val : s → _)) = I := by
  obtain ⟨s, u, v⟩ := (Submodule.fg_span_iff_fg_span_finset_subset {g | g ∈ I ∧ g.IsHomogeneous d}).1 (IsNoetherian.noetherian (Ideal.span _))
  refine ⟨s, fun j => (u j.2).2, ?_⟩
  rw [gen, Subtype.range_coe_subtype, Finset.setOf_mem, ← show Ideal.span _ = Ideal.span (s : Set (CombinatoricsGraphNs8 N A)) from v]
  exact Ideal.ext fun f => (h f).symm

end ProjectiveVarieties.K.CoreArithmeticNs3740
