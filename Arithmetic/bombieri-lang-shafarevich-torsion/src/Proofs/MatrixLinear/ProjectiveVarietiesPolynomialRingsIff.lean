import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties

namespace MatrixLinearNs2236
variable {s N d : ℕ} {A B K : Type} [CommRing A] [CommRing B] [Field K]

theorem polynomial_rings_iff_lem_60 (O : ValuationSubring K) {x : K} : O.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀]
  refine ⟨fun h => ⟨fun z => by simp [z] at h, h.le, by rw [h, inv_one]⟩, fun ⟨a, b, c⟩ => le_antisymm b ?_⟩
  exact (inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 a))).1 c

theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (O : ValuationSubring K) {F : PolynomialRingsNs1434 s N K} (h : F ≠ 0) :
    ∃ α, F.coeff α ≠ 0 ∧ ∀ β, (C (F.coeff α)⁻¹ * F).coeff β ∈ O := by
  obtain ⟨α, m, e⟩ := F.support.exists_max_image (fun α => O.valuation (F.coeff α)) (support_nonempty.2 h)
  have z := mem_support_iff.1 m
  refine ⟨α, z, fun β => ?_⟩
  rw [coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 ((map_ne_zero _).2 z)), mul_one]
  by_cases b : β ∈ F.support
  · exact e β b
  · simp [notMem_support_iff.1 b]

theorem ideal_eventually_lem {J J' : Type} {G : J → CombinatoricsGraphNs8 N A} {G' : J' → CombinatoricsGraphNs8 N A}
    (h : Submodule.span A (Set.range G) ≤ Submodule.span A (Set.range G')) : gen G ≤ gen G' :=
  Ideal.span_le.2 fun _ m => Submodule.span_subset_span A (CombinatoricsGraphNs8 N A) _ (h (Submodule.subset_span m))

theorem matrix_linear_eq_of_ideal_lem_82 (k : IsIdealIffPred12) (ψ : A →+* B) {I : Ideal (CombinatoricsGraphNs8 N B)} (h : IsAbsExistsPred10 I = I) :
    IsAbsExistsPred10 (I.comap (map ψ)) = I.comap (map ψ) :=
  le_antisymm (fun f m => Ideal.mem_comap.2 (h.le fun l => (m l).imp fun e p => by
    simpa using Ideal.mem_comap.1 p)) (k N A _).1

theorem matrix_linear_eq_lem_8564 (k : IsSubmoduleCoeffExistsPred) (ψ : A →+* B) (F : PolynomialRingsNs1434 s N A) : gen (mvpoly_poly_log_height_le_lem_8 d (map ψ F)) = (gen (mvpoly_poly_log_height_le_lem_8 d F)).map (map ψ) := by
  obtain ⟨e, -, h⟩ := (k s N d).1
  have : mvpoly_poly_log_height_le_lem_8 d (map ψ F) = map ψ ∘ mvpoly_poly_log_height_le_lem_8 d F := funext fun β => MvPolynomial.ext _ _ fun α => by
    rw [h, Function.comp_apply, coeff_map, coeff_map, h]
  rw [this, gen, gen, Ideal.map_span, Set.range_comp]

theorem matrix_linear_eq_lem_4704 (k : IsSubmoduleCoeffExistsPred) (u : A) (F : PolynomialRingsNs1434 s N A) : gen (mvpoly_poly_log_height_le_lem_8 d (C u * F)) ≤ gen (mvpoly_poly_log_height_le_lem_8 d F) := by
  obtain ⟨e, -, h⟩ := (k s N d).1
  refine Ideal.span_le.2 (Set.range_subset_iff.2 fun β => ?_)
  have : mvpoly_poly_log_height_le_lem_8 d (C u * F) β = C u * mvpoly_poly_log_height_le_lem_8 d F β := MvPolynomial.ext _ _ fun α => by rw [h, coeff_C_mul, coeff_C_mul, h]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨β, rfl⟩)

theorem matrix_linear_eq_lem_1236 (k : CoreArithmeticStruct302) {F : PolynomialRingsNs1434 s N A} (h : IsSuppSubsetPred d F) (u : Aˣ) (g : GL (Fin N) A) :
    polyIdealPrimeDef d (C (u : A) * matrixSumMatrixDef_20 g.val F) = move g (polyIdealPrimeDef d F) := by
  have a : gen (mvpoly_poly_log_height_le_lem_8 d (C (u : A) * matrixSumMatrixDef_20 g.val F)) = gen (mvpoly_poly_log_height_le_lem_8 d (matrixSumMatrixDef_20 g.val F)) := le_antisymm (matrix_linear_eq_lem_4704 k.mvpoly_poly_log_height_le_lem_8 _ _) (by
    have := matrix_linear_eq_lem_4704 (d := d) k.mvpoly_poly_log_height_le_lem_8 (u⁻¹ : Aˣ).val (C (u : A) * matrixSumMatrixDef_20 g.val F)
    rwa [← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul] at this)
  have b := ((k.mvpoly_poly_log_height_le_lem_8 s N d).2 A F h).2.1 g
  have c := k.move N A (gen (mvpoly_poly_log_height_le_lem_8 d F)) g
  rw [polyIdealPrimeDef, polyIdealPrimeDef, a, le_antisymm (ideal_eventually_lem b.le) (ideal_eventually_lem b.ge), c.2.2.2.2.1, c.2.2.2.1]

theorem lift (O : ValuationSubring K) (g : GL (Fin N) K) (h : ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) :
    ∃ g₀ : GL (Fin N) O, g₀.val.map O.subtype = g.val := by
  have e : ∀ (a b : Matrix (Fin N) (Fin N) O), a.map O.subtype * b.map O.subtype = 1 → a * b = 1 := fun a b p =>
    Matrix.map_injective (f := O.subtype) Subtype.val_injective (by
      show (a * b).map O.subtype = (1 : Matrix (Fin N) (Fin N) O).map O.subtype
      rw [Matrix.map_mul, p, Matrix.map_one _ (map_zero _) (map_one _)])
  exact ⟨⟨.of fun i j => ⟨_, (h i j).1⟩, .of fun i j => ⟨_, (h i j).2⟩, e _ _ g.mul_inv, e _ _ g.inv_mul⟩, rfl⟩

theorem witt_subspace_eq_of_mvpoly_poly_lem_2 (ψ : A →+* B) (g : Matrix (Fin N) (Fin N) A) (f : CombinatoricsGraphNs8 N A) :
    map ψ (subst g f) = subst (g.map ψ) (map ψ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q a b => simp only [subst, map_add] at a b ⊢; rw [a, b]
  | mul_X p i a => simp only [subst, map_mul] at a ⊢; rw [a]; simp

theorem matrix_linear_eq_of_ideal_lem_62 (k : IsIdealMatrixIffPred) (ψ : A →+* B) (g₀ : GL (Fin N) A) (g : GL (Fin N) B) (e : g₀.val.map ψ = g.val)
    (I : Ideal (CombinatoricsGraphNs8 N B)) : (move g I).comap (map ψ) = move g₀ (I.comap (map ψ)) := by
  have a : move g₀⁻¹ ((move g I).comap (map ψ)) = I.comap (map ψ) := Ideal.ext fun f => by
    rw [← (k N A _ g₀).2.1, (k N A _ g₀⁻¹).2.2.1, inv_mul_cancel, (k N A _ g₀).1, Ideal.mem_comap, Ideal.mem_comap, witt_subspace_eq_of_mvpoly_poly_lem_2, e,
      (k N B I g).2.1]
  rw [← a, (k N A _ g₀⁻¹).2.2.1, inv_mul_cancel, (k N A _ g₀).1]

end MatrixLinearNs2236

open MatrixLinearNs2236 in
theorem matrix_linear_eq_lem_12742 : CoreArithmeticStruct302 → IsIdealEqPred12 → ArtinGaloisNs8 → IsValExistsPred22 := by
  intro k artin_galois_eq_zero_of_mvpoly_poly_lem_20 tac_step_34 s N n d a b K _ O F mu
  have matrixLinearDef_1370 : ∀ (L : Type) [Field L] (G : PolynomialRingsNs1434 s N L), IsAbsExistsPred10 (polyIdealPrimeDef d G) = polyIdealPrimeDef d G := fun L _ G => (k.sat N L _).2.1
  refine ⟨fun z => ⟨?_, fun m => ⟨⟨fun _ => trivial, ?_⟩, ?_⟩⟩, matrix_linear_eq_lem_1236 k mu, fun ⟨⟨p1, α, p2⟩, m⟩ =>
    ⟨⟨⟨p1, α, p2⟩, _, ?_, artin_galois_eq_zero_of_mvpoly_poly_lem_20 N n d a b O _ m fun u f u0 h => ?_, m.canonical⟩, fun u g u1 h => ?_, fun L _ _ O' e => ?_⟩⟩
  · obtain ⟨α, q, r⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 O z
    exact ⟨Units.mk0 _ (inv_ne_zero q), r, α, by rw [Units.val_mk0, coeff_C_mul, inv_mul_cancel₀ q, map_one]⟩
  · obtain ⟨α, q, -⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 O z
    exact ⟨α, (polynomial_rings_iff_lem_60 ⊤).2 ⟨q, trivial, trivial⟩⟩
  · let ψ : K →+* (⊤ : ValuationSubring K) := (RingHom.id K).codRestrict _ fun _ => trivial
    have e : (polyIdealPrimeDef d F).map (map ψ) = (polyIdealPrimeDef d F).comap (map (⊤ : ValuationSubring K).subtype) :=
      le_antisymm (Ideal.map_le_iff_le_comap.2 fun f q => by
        rw [Ideal.mem_comap, Ideal.mem_comap, map_map, show (⊤ : ValuationSubring K).subtype.comp ψ = RingHom.id K from rfl, map_id]
        exact q) fun f q => by
          have := Ideal.mem_map_of_mem (map ψ) (Ideal.mem_comap.1 q)
          rwa [map_map, show ψ.comp (⊤ : ValuationSubring K).subtype = RingHom.id _ from rfl, map_id] at this
    have := ((k.sat N K _).2.2.2.2.2.2 _ ψ).2.2.2.2 n d a b m
    rwa [e, matrix_linear_eq_of_ideal_lem_82 k.sat _ (matrixLinearDef_1370 K F)] at this
  · rw [(tac_step_34 N K K O O (RingHom.id O) _ fun _ => rfl).1, matrixLinearDef_1370]
  · rw [Ideal.mem_comap, map_mul, map_C] at h
    exact (Ideal.unit_mul_mem_iff_mem _ ((Ne.isUnit fun z => u0 (Subtype.ext z)).map C)).1 h
  · obtain ⟨u0, core_arithmetic_eq_lem_20322, -⟩ := (polynomial_rings_iff_lem_60 O).1 u1
    obtain ⟨g₀, e⟩ := lift O g h
    have it := fun G : PolynomialRingsNs1434 s N K => (k.matrixSumMatrixDef_20 s N K G).2.2.2.2.2.2.2.2.1 O.toSubring
    have matrixLinearDef_962 : ∀ c, matrixSumMatrixDef_20 (g⁻¹).val (C c * (C u * matrixSumMatrixDef_20 g.val F)) = C (c * u) * F := fun c => by
      rw [← mul_assoc, ← C_mul, (k.matrixSumMatrixDef_20 s N K _).2.2.1, (k.matrixSumMatrixDef_20 s N K _).2.1, Units.mul_inv, (k.matrixSumMatrixDef_20 s N K _).1]
    have core_arithmetic_le_lem_4728 : ∀ β, (C u * matrixSumMatrixDef_20 g.val F).coeff β ∈ O := fun β => by
      rw [coeff_C_mul]
      exact mul_mem core_arithmetic_eq_lem_20322 (it F g.val p1 (fun i j => (h i j).1) β)
    refine ⟨⟨core_arithmetic_le_lem_4728, ?_⟩, ?_⟩
    · obtain ⟨β, q, r⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 O (F := C u * matrixSumMatrixDef_20 g.val F) fun z => by
        have := matrixLinearDef_962 1
        rw [z, mul_zero, matrixSumMatrixDef_20, map_zero, one_mul] at this
        refine ((polynomial_rings_iff_lem_60 O).1 p2).1 ?_
        rw [(mul_eq_zero.1 this.symm).resolve_left (C_ne_zero.2 u0)]
        simp
      have := it _ (g⁻¹).val r (fun i j => (h i j).2) α
      rw [matrixLinearDef_962, coeff_C_mul] at this
      replace this := (O.valuation_le_one_iff _).2 this
      rw [map_mul, map_mul, u1, p2, mul_one, mul_one] at this
      exact ⟨β, (polynomial_rings_iff_lem_60 O).2 ⟨q, core_arithmetic_le_lem_4728 β, (O.valuation_le_one_iff _).1 this⟩⟩
    · have := matrix_linear_eq_lem_1236 k mu (Units.mk0 u u0) g
      rw [Units.val_mk0] at this
      rw [this, matrix_linear_eq_of_ideal_lem_62 k.move _ g₀ g e]
      exact (k.val_fld_2112 N n a b O _ g₀).2 d m
  · have up : ∀ x ∈ O, algebraMap K L x ∈ O' := fun x q => ValuationSubring.mem_comap.1 (e.ge q)
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := (polynomial_rings_iff_lem_60 O).1 p2
    refine ⟨⟨fun β => by rw [coeff_map]; exact up _ (p1 β), α, ?_⟩, ?_⟩
    · rw [coeff_map]
      exact (polynomial_rings_iff_lem_60 O').2 ⟨(map_ne_zero _).2 witt_subspace_eq_lem_336, up _ core_arithmetic_exists_lem_182, by rw [← map_inv₀]; exact up _ matrix_linear_ne_zero_lem_334⟩
    · let f : O →+* O' := ((algebraMap K L).comp O.subtype).codRestrict O' fun x => up _ x.2
      have e1 : polyIdealPrimeDef d (map (algebraMap K L) F) = (polyIdealPrimeDef d F).map (map (algebraMap K L)) := by
        rw [polyIdealPrimeDef, polyIdealPrimeDef, matrix_linear_eq_lem_8564 k.mvpoly_poly_log_height_le_lem_8, (k.field N K L _).2.1]
      have := ((k.sat N O _).2.2.2.2.2.2 _ f).2.2.2.2 n d a b m
      rwa [← (tac_step_34 N K L O O' f _ fun _ => rfl).2, ← e1, matrix_linear_eq_of_ideal_lem_82 k.sat _ (matrixLinearDef_1370 L _)] at this

end ProjectiveVarieties
