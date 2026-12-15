import Proofs.PolynomialRings.SmoothHypersurfacesSuppAbsLe
import Proofs.PolynomialRings.PolynomialRingsNs2256TensorLiouvilleEq
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces

namespace PolynomialRingsNs2256

theorem artin_galois_eq_lem_3136 {p : ℕ} {E L : Type} [Field E] [Field L] (f : E →+* L) (τ : Fin p → E) (i : Fin (p + 1)) :
    f (mvpoly_poly_eq_lem τ i) = mvpoly_poly_eq_lem (fun a => f (τ a)) i := by
  refine Fin.cases ?_ (fun a => ?_) i
  · exact map_one f
  · rfl

theorem ideal_exists_of_prime_lem (complexAnalyticDef_42 : IsPolynomialRingsEqPred1062) (artin_galois_le_lem_2234 : IsMvpolyPolyEqPred100) (gi : IsMvpolyPolyCoeffIffPred12) (artin_galois_eq_lem_276 : PolynomialRingsStruct350) (co : Core) (n d p : ℕ) (k E L J : Type)
    [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    [Finite J] (τ : Fin p → L) (F : MvPolynomial (Fin n) L) (h : J → GL (Fin n) L) (τ₀ : Fin p → E)
    (F₀ : MvPolynomial (Fin n) E) (h₀ : J → GL (Fin n) E) (hτ : ∀ a, algebraMap E L (τ₀ a) = τ a)
    (hF : map (algebraMap E L) F₀ = F) (hh : ∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val)
    (fg : (⊤ : IntermediateField k E).FG) (hd : 3 ≤ d) (hp : 0 < p) (polynomial_rings_eq_lem_3548 : AlgebraicIndependent k τ)
    (ho : F.IsHomogeneous d) (matrix_linear_le_lem_2338 : IsSmoothForm F)
    (convex_measure_eq_lem_4656 : ∀ (D : Derivation k L L) Y, coeff_abs_eq_lem_2 D F = arithmeticAction Y F → ∀ a, D (τ a) = 0)
    (gen : ∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → ∀ y : E, D (algebraMap E L y) = 0) :
    ∃ (m : ℕ) (s : L), 0 < m ∧ s ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O → ∀ i,
      (∃ (z : Fin p → L) (M : Matrix (Fin p) (Fin p) L), O.valuation (s * mvpoly_poly_eq_lem τ i) ≤ O.valuation M.det ^ m ∧
        ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
      ∀ j, ArtinGaloisNs3078 O (subst (h j).val F) → ∃ (α : Fin p → ConvexMeasureNs88 n) (M : Matrix (Fin p) (Fin p) L),
        O.valuation (s * mvpoly_poly_eq_lem τ i) ≤ O.valuation M.det ^ m ∧
          ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((subst (h j).val F).coeff (α b)) := by
  haveI : CharZero k := (algebraMap k ℂ).charZero
  have inj : Function.Injective (algebraMap E L) := (algebraMap E L).injective
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by omega
  obtain ⟨e⟩ := complexAnalyticDef_42 n d
  obtain ⟨ext, rep⟩ := (artin_galois_eq_lem_276 k L).2.2 E
  have kill : ∀ D : Derivation k E E, (∀ a, D (τ₀ a) = 0) → D = 0 := fun D hD => by
    obtain ⟨D', hD'⟩ := ext D
    refine Derivation.ext fun y => inj ?_
    rw [← hD', gen D' (fun a => by rw [← hτ, hD', hD, map_zero]) y, Derivation.zero_apply, map_zero]
  have h_step_hyp_46288 : AlgebraicIndependent k τ₀ := AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k E L) (by
    have : (IsScalarTower.toAlgHom k E L) ∘ τ₀ = τ := funext hτ
    rwa [this])
  have tb : IsTranscendenceBasis k τ₀ := polynomial_rings_prop_lem_560 h_step_hyp_46288 fun y => ((artin_galois_eq_lem_276 k E).1 _ y).2 fun D hD => by
    rw [kill D fun a => hD _ ⟨a, rfl⟩, Derivation.zero_apply]
  obtain ⟨δ, hδ⟩ := (artin_galois_eq_lem_276 k E).2.1 p τ₀ h_step_hyp_46288
  have h_step_hyp_55278 : F₀.IsHomogeneous d := IsHomogeneous.of_map inj (by rwa [hF])
  have mp := fun P : MvPolynomial (Fin n) E => (artin_galois_le_lem_2234 n E P).2.2.2.2.2.1 L (algebraMap E L)
  have down : ∀ (O : ValuationSubring L) (P : MvPolynomial (Fin n) E), Over k O → P.IsHomogeneous d →
      (∀ α, (map (algebraMap E L) P).coeff α ∈ O) →
      (∃ l, O.valuation (val (map (algebraMap E L) P) (e.φ l)) = 1) → ArtinGaloisNs3078 (O.comap (algebraMap E L)) P := by
    intro O P hO hP h1 ⟨l, hl⟩
    refine (gi n d e E _ P hP (val_eq_lem_368 (k := k) _ (fun a => ?_) core_arithmetic_exists_lem_828)).2 ⟨fun α => ?_, l, ?_⟩
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact hO a
    · rw [ValuationSubring.mem_comap, ← coeff_map]
      exact h1 α
    · rw [(mp P).2.2.2.1] at hl
      exact val_eq_lem_164 O _ _ hl
  have h_step_hyp_56458 : IsSmoothForm F₀ := by
    have h_finrank_le_hyp_120 : (d : L) ≠ 0 := by
      rw [← map_natCast (algebraMap k L)]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 core_arithmetic_exists_lem_828)
    obtain ⟨l, hl⟩ := e.ne L F h_finrank_le_hyp_120 ho matrix_linear_le_lem_2338
    obtain ⟨G, hG, hs⟩ := down ⊤ F₀ (fun _ => ValuationSubring.mem_top _) h_step_hyp_55278 (fun _ => ValuationSubring.mem_top _)
      ⟨l, by
        rw [hF]
        exact (tensor_liouville_eq_zero_lem_2 ⊤ _).2 ⟨hl, ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩⟩
    rw [← hG]
    exact ((artin_galois_le_lem_2234 n _ G).2.2.2.2.2.1 E _).2.2.2.2 hs
  have h_step_hyp_46750 : ∀ (D : Derivation k E E) Y, coeff_abs_eq_lem_2 D F₀ = arithmeticAction Y F₀ → D = 0 := fun D Y hY => by
    obtain ⟨D', hD'⟩ := ext D
    have e1 : coeff_abs_eq_lem_2 D' F = map (algebraMap E L) (coeff_abs_eq_lem_2 D F₀) := by
      refine MvPolynomial.ext _ _ fun α => ?_
      rw [((artin_galois_le_lem_2234 n L F).2.2.2.2.2.2.2.2.2 k D').1, coeff_map, ((artin_galois_le_lem_2234 n E F₀).2.2.2.2.2.2.2.2.2 k D).1, ← hF, coeff_map, hD']
    rw [hY, (mp F₀).2.1, hF] at e1
    refine kill D fun a => inj ?_
    rw [← hD', hτ, convex_measure_eq_lem_4656 D' _ e1 a, map_zero]
  obtain ⟨m, s, hm, hs, H⟩ := co n d p k E J τ₀ δ F₀ h₀ hd hp fg tb hδ h_step_hyp_55278 h_step_hyp_56458 h_step_hyp_46750
  refine ⟨m, algebraMap E L s, hm, (map_ne_zero _).2 hs, fun O hO i => ?_⟩
  have h_le_hyp_7466 : Over k (O.comap (algebraMap E L)) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO a
  obtain ⟨⟨z, hz⟩, H2⟩ := H _ h_le_hyp_7466 i
  have e1 : algebraMap E L (s * mvpoly_poly_eq_lem τ₀ i) = algebraMap E L s * mvpoly_poly_eq_lem τ i := by
    rw [map_mul, artin_galois_eq_lem_3136, funext hτ]
  refine ⟨⟨fun b => algebraMap E L (z b), (algebraMap E L).mapMatrix (Matrix.of fun b a => δ a (z b) / z b), ?_,
    fun D b => ?_⟩, fun j hj => ?_⟩
  · rw [← e1, ← RingHom.map_det]
    exact artin_galois_eq_of_mvpoly_poly_lem_340 O _ _ _ _ hz
  · rw [rep p τ₀ δ tb hδ D (z b), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀, hτ]
    ring
  · have e2 : map (algebraMap E L) (subst (h₀ j).val F₀) = subst (h j).val F := by rw [(mp F₀).1, hh, hF]
    have g1 := (gi n d e L O _ ((artin_galois_le_lem_2234 n L F).2.2.1 (h j).val d ho) (val_eq_lem_368 (k := k) _ hO core_arithmetic_exists_lem_828)).1 hj
    rw [← e2] at g1
    obtain ⟨α, hα⟩ := H2 j (down O _ hO ((artin_galois_le_lem_2234 n E F₀).2.2.1 (h₀ j).val d h_step_hyp_55278) g1.1 g1.2)
    refine ⟨α, (algebraMap E L).mapMatrix (Matrix.of fun b a => δ a ((subst (h₀ j).val F₀).coeff (α b))), ?_,
      fun D b => ?_⟩
    · rw [← e1, ← RingHom.map_det]
      exact artin_galois_eq_of_mvpoly_poly_lem_340 O _ _ _ _ hα
    · rw [← e2, coeff_map, rep p τ₀ δ tb hδ D]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hτ]

end PolynomialRingsNs2256

theorem polynomial_rings_eq_lem_6946 : IsPolynomialRingsEqPred1062 → IsMvpolyPolyEqPred100 → IsMvpolyPolyCoeffIffPred12 → PolynomialRingsStruct350 → Core → IsMatrixExistsPred130 := by
  intro complexAnalyticDef_42 artin_galois_le_lem_2234 gi artin_galois_eq_lem_276 co n d p k L J _ _ _ _ _ τ F h hd hp polynomial_rings_eq_lem_3548 ho matrix_linear_le_lem_2338 convex_measure_eq_lem_4656 gen
  obtain ⟨E, τ₀, F₀, h₀, hτ, hF, hh, fg, kill⟩ := PolynomialRingsNs2256.coeff_eq_zero_of_mvpoly_poly_lem_50 (k := k) τ F h
  refine PolynomialRingsNs2256.ideal_exists_of_prime_lem complexAnalyticDef_42 artin_galois_le_lem_2234 gi artin_galois_eq_lem_276 co n d p k E L J τ F h τ₀ F₀ h₀ hτ hF hh fg hd hp polynomial_rings_eq_lem_3548 ho matrix_linear_le_lem_2338 convex_measure_eq_lem_4656 fun D hD y => ?_
  refine kill D hD (fun α => ?_) (gen D hD).2 y
  rw [← ((artin_galois_le_lem_2234 n L F).2.2.2.2.2.2.2.2.2 k D).1, (gen D hD).1]
  simp

end SmoothHypersurfaces
