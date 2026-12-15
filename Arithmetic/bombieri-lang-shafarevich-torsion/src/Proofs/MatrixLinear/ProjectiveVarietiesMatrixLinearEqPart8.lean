import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8
import Proofs.MatrixLinear.MatrixLinearNs1954PolynomialRingsNs1928

set_option autoImplicit false
namespace ProjectiveVarieties
open MvPolynomial SmoothHypersurfaces MatrixLinearNs1954

theorem MatrixLinearNs1954.matrix_linear_eq_lem_116 (cr : MatrixLinearNs724) {N n a c : ℕ} {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (e : ℕ) (γ : polynomialRingsDef_1168 N n a A) (G : Fin c → CombinatoricsGraphNs8 N A)
    (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N) (l l' : Fin N) (S S' : Fin a → Fin (n + 1) → Fin N) :
    map ψ (rel e γ G κ μ l l' S S') = rel e (fun l S => map ψ (γ l S)) (complexAnalyticDef_134 ψ G) κ μ l l' S S' := by
  have h : ∀ s : Fin (n + 1) → Fin N, map ψ (Matrix.of fun i j => sum_eq_lem_1670 G κ (μ i) (X (s j))).det =
      (Matrix.of fun i j => sum_eq_lem_1670 (complexAnalyticDef_134 ψ G) κ (μ i) (X (s j))).det := fun s => by
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    exact ((cr N c A G κ (μ i)).2.2.2.2 B ψ (X (s j))).symm.trans (congrArg _ (map_X ψ (s j)))
  unfold rel
  rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_X, map_X, map_prod, map_prod]
  simp only [h]

theorem matrix_linear_iff_lem_720 : IsIdealIffPred12 → IsDerivSumIffPred → MatrixLinearNs724 → IsMatrixLinearIffPred112 → IsInjExistsPred12 := by
  intro polynomialRingsDef_692 gb cr ci N n d a b E J _ _ G₀ ⟨hom, has_deriv_deriv_eq_lem_10, e, γ₀, can⟩
  have on : ∀ (A J : Type) [CommRing A] [Fintype J] (G : J → CombinatoricsGraphNs8 N A) (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k),
      ArtinGaloisNs2186 (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0 := fun A J _ _ G k _ φ x => ((gb N A J G).1 k φ x).1
  have matrix_linear_eq_zero_of_mvpoly_poly_lem_124 : ∀ (J : Type) [Fintype J] (F : J → CombinatoricsGraphNs8 N E) f, MvpolyPolyMvpolyStruct22 F f → ∀ l, ∃ e : ℕ, (X l * f) ^ e ∈ Ideal.span (Set.range F) :=
    fun J _ F f h => (polynomialRingsDef_692 N E (gen F)).2.2.2.2.1 f fun k _ φ x o => h k φ x ((on E J F k φ x).1 o)
  suffices h : PolynomialRingsNs1928 E fun A _ ι => ∀ G : J → CombinatoricsGraphNs8 N A, complexAnalyticDef_134 ι G = G₀ → IdealStruct78 (N - (n + 1)) G ∧ ∃ e γ, WittSubspaceNs614 n a b e (gen G) γ by
    obtain ⟨T, f, h⟩ := h
    exact ⟨T, f, fun A _ ι G i s q => ⟨fun j => IsHomogeneous.of_map i ((congrFun q j).symm ▸ hom j : (complexAnalyticDef_134 ι G j).IsHomogeneous d), h A ι i s G q⟩⟩
  by_cases le : n + 1 ≤ N
  swap
  · refine (matrix_det_eq_lem_252 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (F₀ := G₀) (f₀ := 1) fun k _ φ x o => absurd ?_ le).mono fun A _ ι _ h G q => ?_
    · have o' := (on E J G₀ k φ x).2 o
      obtain ⟨w, c, abelianHeightsDef_260, complexAnalyticDef_38, -⟩ := can.2 k φ x o'.1 o'.2
      exact ((((gb N E J G₀).1 k φ x).2 o').2 n w ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩).1
    · have z : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), ¬ ArtinGaloisNs2186 (gen G) φ x := fun k _ φ x o =>
        one_ne_zero ((eval₂_one φ x).symm.trans (h G 1 (congrFun q) (map_one _) k φ x ((on A J G k φ x).1 o)))
      exact ⟨fun k _ φ x o => absurd o (z k φ x), 0, fun _ _ => 0, fun _ _ => isHomogeneous_zero _ _ _, fun k _ φ x x0 o => absurd ⟨x0, o⟩ (z k φ x)⟩
  have c := (ci N n a b e E J G₀ γ₀ has_deriv_deriv_eq_lem_10 le can.1).1 can
  obtain ⟨m, t, ht⟩ := MatrixLinearNs1954.fin (F := G₀) (H := fun s : {s : (Fin (N - (n + 1)) → J) × (Fin (N - (n + 1)) → Fin N) × CombinatoricsGraphNs8 N E //
      ∀ j, s.2.2 * G₀ j ∈ gen (G₀ ∘ s.1)} => s.1.2.2 * mvpolyPolyMvpolyDef G₀ s.1.1 s.1.2.1) fun k _ φ x o => by
    obtain ⟨ι, κ, h, p, q⟩ := has_deriv_deriv_eq_lem_10 k φ x ((on E J G₀ k φ x).2 o)
    exact ⟨⟨(ι, κ, h), p⟩, q⟩
  have a1 := MatrixLinearNs1954.lift fun i => (t i).1.2.2
  have a2 := MatrixLinearNs1954.lift (Function.uncurry γ₀)
  have a3 := nz matrix_linear_eq_zero_of_mvpoly_poly_lem_124 ht
  have polynomial_rings_le_lem_1128 := PolynomialRingsNs1928.all fun i => PolynomialRingsNs1928.all fun j => MatrixLinearNs2798 ((t i).2 j)
  have polynomial_rings_le_lem_1056 := nz matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (F₀ := G₀) (H₀ := Function.uncurry γ₀) fun k _ φ x o => by
    obtain ⟨l, S, q⟩ := (c k φ x ((on E J G₀ k φ x).2 o)).1
    exact ⟨(l, S), q⟩
  have polynomial_rings_exists_lem_148 := PolynomialRingsNs1928.all fun ι : Fin (N - (n + 1)) → J => PolynomialRingsNs1928.all fun κ => PolynomialRingsNs1928.all fun μ => PolynomialRingsNs1928.all fun l => PolynomialRingsNs1928.all fun l' => PolynomialRingsNs1928.all fun S => PolynomialRingsNs1928.all fun S' =>
    matrix_det_eq_lem_252 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (F₀ := G₀) (f₀ := rel e γ₀ (G₀ ∘ ι) κ μ l l' S S') fun k _ φ x o => (c k φ x ((on E J G₀ k φ x).2 o)).2 ι κ μ l l' S S'
  refine (a1.core_arithmetic_eq_lem_264 (a2.core_arithmetic_eq_lem_264 (a3.core_arithmetic_eq_lem_264 (polynomial_rings_le_lem_1128.core_arithmetic_eq_lem_264 (polynomial_rings_le_lem_1056.core_arithmetic_eq_lem_264 polynomial_rings_exists_lem_148))))).mono ?_
  rintro A _ ι inj ⟨⟨h, mvpoly_poly_eq_lem_1986⟩, ⟨γ, polynomial_rings_eq_lem_4406⟩, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ G rfl
  obtain rfl : (fun l S => map ι (γ (l, S))) = γ₀ := funext fun l => funext fun S => polynomial_rings_eq_lem_4406 (l, S)
  have s : IdealStruct78 (N - (n + 1)) G := fun k _ φ x o => by
    obtain ⟨i, q⟩ := polynomial_rings_eq_lem_3516 G (fun i => h i * mvpolyPolyMvpolyDef G (t i).1.1 (t i).1.2.1) (fun _ => rfl)
      (fun i => (map_mul _ _ _).trans (congrArg₂ (· * ·) (mvpoly_poly_eq_lem_1986 i) (((gb N A J G).2.2.2 E ι).2.1 _ _ _).symm)) k φ x ((on A J G k φ x).1 o)
    exact ⟨_, _, h i, fun j => polynomial_rings_exists_lem_690 i j (G ∘ (t i).1.1) _ (fun _ => rfl) ((map_mul _ _ _).trans (congrArg (· * map ι (G j)) (mvpoly_poly_eq_lem_1986 i))), q⟩
  refine ⟨s, e, fun l S => γ (l, S), (ci N n a b e A J G _ s le fun l S => IsHomogeneous.of_map inj (can.1 l S)).2 fun k _ φ x o => ⟨?_,
    fun ι' κ μ l l' S S' => val_fld_2500 ι' κ μ l l' S S' G _ (fun _ => rfl) (MatrixLinearNs1954.matrix_linear_eq_lem_116 cr ι e _ _ κ μ l l' S S') k φ x ((on A J G k φ x).1 o)⟩⟩
  obtain ⟨i, q⟩ := core_arithmetic_le_lem_4402 G γ (fun _ => rfl) polynomial_rings_eq_lem_4406 k φ x ((on A J G k φ x).1 o)
  exact ⟨i.1, i.2, q⟩

end ProjectiveVarieties
