import Proofs.PolynomialRings.HComplexAnalytic104
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticEq
import Proofs.ArtinGalois.IArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs1548ArtinGalois1580
import Proofs.AbelianHeights.ArtinGaloisNs1548ArtinGaloisNs1226
import Proofs.ArtinGalois.CoreArithmeticNs1376MvpolyPolyFinrank
import Proofs.ArtinGalois.CoreArithmeticInjNsArtinGaloisEq
import Proofs.ArtinGalois.CoreArithmeticNs3844MatrixLinearEq
import Proofs.ArtinGalois.CoreArithmeticNs3844CoreArithmeticLt

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval eval monomial)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (IsArtinGaloisPropPred116 ArtinGaloisNs1728 mvpoly_poly_coeff_ne_zero_lem)
open scoped IntermediateField

section
variable {L κ σ : Type} [Field L]
theorem val_le_lem_234 [CharZero L] (F : Subfield L) {s : Set L} (h : s ⊆ F) {a : L} (ha : a ∈ IntermediateField.adjoin ℚ s) : a ∈ F :=
  (IntermediateField.adjoin_le_iff (T := F.toIntermediateField fun q => SubfieldClass.ratCast_mem F q)).2 h ha
theorem card_le_of_mvpoly_poly_lem_20 [CharZero L] [Fintype σ] {T : σ → L} (b : IsTranscendenceBasis ℚ T) : Countable L := by
  have al : Algebra.IsAlgebraic (CoreArithmeticNs98 T) L := b.isAlgebraic_field
  have IsTensorLiouvilleLePred : Countable (CoreArithmeticNs98 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  exact Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (CoreArithmeticNs98 T) L).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
theorem tensor_liouville_mem_lem_40 (A : Subring L) {x : κ → L} {N Y : ℕ} (h : ∀ i, N * x i ∈ A) {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ Y) : N ^ Y * aeval x f ∈ A := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine sum_mem fun μ hμ => ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((MvPolynomial.le_totalDegree hμ).trans hf)
  rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
    (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h i) _)
theorem poly_coeff_eq_zero_of_mvpoly_lem {x : κ → L} {p : Polynomial (MvPolynomial κ ℤ)} (hp : p.Monic) {a : L} (e : p.eval₂ (mvpolyPolyDef_146 x) a = 0) (s : L) :
    ∃ q : Polynomial L, q.Monic ∧ q.natDegree = p.natDegree ∧ q.eval (s * a) = 0 ∧
      ∀ k < q.natDegree, q.coeff k = s * aeval x (p.coeff k) * s ^ (q.natDegree - (k + 1)) := by
  refine ⟨(p.map (mvpolyPolyDef_146 x)).scaleRoots s, (Polynomial.monic_scaleRoots_iff s).2 (hp.map _),
    by rw [Polynomial.natDegree_scaleRoots, hp.natDegree_map],
    by rw [Polynomial.scaleRoots_eval_mul, Polynomial.eval_map, e, mul_zero], fun k h => ?_⟩
  rw [Polynomial.natDegree_scaleRoots] at h ⊢
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt h
  rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_map, hr, show k + r + 1 - k = r + 1 by omega,
    show k + r + 1 - (k + 1) = r by omega]
  show aeval x (p.coeff k) * _ = _
  ring
theorem polynomial_rings_exists_lem_814 {x : κ → L} {T : σ → L} {N : ℕ} (h : ∀ i, N * x i ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) {a : L} (ha : a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 x) : ∃ k, N ^ k * a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := by
  obtain ⟨p, hp, e⟩ := poly_coeff_iff_lem_4.1 ha
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := poly_coeff_eq_zero_of_mvpoly_lem hp e ((N : L) ^ ∑ k ∈ Finset.range p.natDegree, (p.coeff k).totalDegree)
  refine ⟨_, artin_galois_mem_of_poly_coeff_lem_12 witt_subspace_eq_lem_336 (fun k => ?_) matrix_linear_ne_zero_lem_334⟩
  rcases lt_trichotomy k q.natDegree with c | rfl | c
  · rw [core_arithmetic_exists_lem_1208 k c]
    exact mul_mem (tensor_liouville_mem_lem_40 _ h (Finset.single_le_sum (f := fun k => (p.coeff k).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (core_arithmetic_exists_lem_182 ▸ c)))) (pow_mem (pow_mem (natCast_mem _ N) _) _)
  · rw [witt_subspace_eq_lem_336.coeff_natDegree]; exact one_mem _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt c]; exact zero_mem _
theorem polynomial_rings_le_lem_1832 {x : κ → L} {T : σ → L} (h : ∀ i, x i ∈ mvpolyPolyDef_588 T) : polynomial_rings_mem_of_mvpoly_poly_lem_112 x ≤ mvpolyPolyDef_588 T :=
  fun _ ha => artin_galois_mem_lem_256.2 fun O h1 h2 => artin_galois_iff_lem_48.1 ha O fun i => artin_galois_mem_lem_256.1 (h i) O h1 h2
theorem mvpoly_poly_eq_lem_1000 [CharZero L] {x : κ → L} (h : ∀ i, IsAlgebraic ℚ (x i)) {a : L} (ha : a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 x) : IsAlgebraic ℚ a :=
  IsIntegral.isAlgebraic ((artin_galois_iff_lem_806 (algebraMap ℚ L)).2 fun O c => artin_galois_iff_lem_48.1 ha O fun i => (artin_galois_iff_lem_806 _).1 (h i).isIntegral O c)
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1140 [CharZero L] [Fintype κ] {m X Y Z N : ℕ} {S : Fin m → ℂ} {T : σ → L} {ξ : Fin m → L} {ev : mvpolyPolyDef_588 T →+* ℂ}
    (h : ArtinGaloisNs80 S X Z T ξ ev N) (e : κ → Fin m) {f : MvPolynomial κ ℤ} (hf : MatrixLinearNs1270 f Y (2 ^ Y)) :
    CoreArithmeticNs1650 T (N ^ Y * aeval (fun c => ξ (e c)) f) (X * Y) (2 ^ (X * Y + (Y + X * Y))) := by
  refine ⟨tensor_liouville_mem_lem_40 _ (fun c => (h.hs (e c)).1) (ArtinGaloisNs678.submoduleAbsDef_2 _ f _ _ hf).1, fun φ ρ h1 h2 => ?_⟩
  have a1 := fun c => MatrixLinearNs2372.ComplexAnalyticNs108.I.artin_galois_mem_lem_56 h (e c)
  have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1)) fun c => MatrixLinearNs2372.ComplexAnalyticNs108.I.norm_le_lem_1214 h φ h1 h2 (e c)
  rw [artin_galois_mem_lem_24 φ (pow_mem (natCast_mem _ N) _) (artin_galois_mem_of_mvpoly_poly_lem_90 _ a1 f), artin_galois_eq_zero_lem_8 φ (natCast_mem _ N), mvpoly_poly_mem_lem_304 φ a1, sum_mem_lem,
    norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc, mul_assoc, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _) (by positivity)
theorem mvpoly_poly_eq_lem_926 [CharZero L] [IsAlgClosed L] {T : σ → L} (b : IsTranscendenceBasis ℚ T) {x x' : κ → L}
    (hT : ∀ i, ∃ P : MvPolynomial κ ℤ, aeval x P = T i ∧ aeval x' P = T i)
    (h : ∀ P : MvPolynomial κ ℤ, aeval x P = 0 ↔ aeval x' P = 0) : ∃ (τ : L ≃ₐ[CoreArithmeticNs98 T] L) (E : IntermediateField (CoreArithmeticNs98 T) L),
      (∀ P : MvPolynomial κ ℤ, τ (aeval x P) = aeval x' P ∧ aeval x P ∈ E) ∧
        ∀ a ∈ E, ∃ P Q : MvPolynomial κ ℤ, a = aeval x P / aeval x Q := by
  have al : Algebra.IsAlgebraic (CoreArithmeticNs98 T) L := b.isAlgebraic_field
  have := RingHom.ker_isPrime (mvpolyPolyDef_146 x)
  let F := FractionRing (MvPolynomial κ ℤ ⧸ RingHom.ker (mvpolyPolyDef_146 x))
  have core_arithmetic_le_lem_4728 := RingHom.kerLift_injective (mvpolyPolyDef_146 x)
  have core_arithmetic_le_lem_2850 := RingHom.lift_injective_of_ker_le_ideal (RingHom.ker (mvpolyPolyDef_146 x)) (f := mvpolyPolyDef_146 x') (fun P => (h P).1) fun P => (h P).2
  obtain ⟨α, e1⟩ : ∃ α : F →+* L, ∀ P, α (algebraMap _ F (Ideal.Quotient.mk _ P)) = aeval x P :=
    ⟨IsFractionRing.lift core_arithmetic_le_lem_4728, fun P => IsFractionRing.lift_algebraMap core_arithmetic_le_lem_4728 _⟩
  obtain ⟨β, e2⟩ : ∃ β : F →+* L, ∀ P, β (algebraMap _ F (Ideal.Quotient.mk _ P)) = aeval x' P :=
    ⟨IsFractionRing.lift core_arithmetic_le_lem_2850, fun P => IsFractionRing.lift_algebraMap core_arithmetic_le_lem_2850 _⟩
  have hK : ∀ y : CoreArithmeticNs98 T, (y : L) ∈ α.fieldRange := fun y => val_le_lem_234 _ (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨P, e, -⟩ := hT i
    exact ⟨_, (e1 P).trans e⟩) y.2
  obtain ⟨ψ, e⟩ := CombinatoricsGraphNs720.ext F L L α β (fun a => (artin_galois_iff_lem_806 α).2 fun O c => (artin_galois_iff_lem_806 (algebraMap (CoreArithmeticNs98 T) L)).1
    (al.isAlgebraic a).isIntegral O fun y => by obtain ⟨z, e⟩ := hK y; exact (congrArg (· ∈ O) e).mp (c z))
    (((RingHom.injective_iff_ker_eq_bot α).1 α.injective).trans_le bot_le)
  have matrix_linear_eq_lem_9940 : ∀ P, ψ (aeval x P) = aeval x' P := fun P => by rw [← e1, ← e2, ← e]; rfl
  refine ⟨.ofBijective ⟨ψ, fun y => val_le_lem_234 (ψ.eqLocusField (RingHom.id L)) ?_ y.2⟩ (Algebra.IsAlgebraic.algHom_bijective _),
    α.fieldRange.toIntermediateField hK, fun P => ⟨matrix_linear_eq_lem_9940 P, _, e1 P⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨P, a, c⟩ := hT i
    exact (congrArg ψ a.symm).trans ((matrix_linear_eq_lem_9940 P).trans c)
  · rintro _ ⟨z, rfl⟩
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial κ ℤ ⧸ RingHom.ker (mvpolyPolyDef_146 x)) z
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨P, Q, by rw [map_div₀, e1, e1]⟩
end

variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {ζ : ℂ} {m m₀ l Y : ℕ} {I : CoreArithmeticNs30 C m} {Λ : CoreArithmeticNs428 C ζ m₀ l Y} {L : Type} [Field L] [CharZero L]
  {G : CoreArithmeticNs3620 Λ L} {ξ : Fin m → L}
theorem polynomial_rings_exists_lem_56 (z : IsArtinGaloisMemPred14 C ζ) {s : ℂ ≃+* ℂ} (h : s ζ = ζ) : s (C.ζ 3) = C.ζ 3 :=
  val_le_lem_234 ((s : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) (Set.singleton_subset_iff.2 h) z.2
theorem matrix_linear_exists_of_poly_lem (ok : G.ConvexMeasureSitesNs2 I ξ) : ∃ p, IsCoeffNatDegMvpolyLePred p Y ∧ ∀ j a, p.eval₂ (mvpolyPolyDef_146 fun c => ξ (I.u j c)) (G.U j a) = 0 := by
  obtain ⟨p, s, h⟩ := Λ.small I.c₀
  refine ⟨p, s, fun j a => G.j.injective ?_⟩
  obtain ⟨x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := ok.1.2 j
  have e : G.j.comp (mvpolyPolyDef_146 fun c => ξ (I.u j c)) = mvpolyPolyDef_146 (linear_recurrence_le_lem (C.θ 3) I.c₀ (G.x j)) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun c => by simpa [mvpolyPolyDef_146] using core_arithmetic_le_lem_5916 c
  rw [Polynomial.hom_eval₂, map_zero, ok.2 j a, e]
  exact h _ x1 core_arithmetic_le_lem_5742 a
theorem convex_measure_mem_lem_134 (ok : G.ConvexMeasureSitesNs2 I ξ) (j : Bool) (a : Λ.A) : G.U j a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 ξ := by
  obtain ⟨p, s, e⟩ := matrix_linear_exists_of_poly_lem ok
  exact artin_galois_iff_lem_48.2 fun O h => artin_galois_iff_lem_48.1 (poly_coeff_iff_lem_4.2 ⟨p, s.1, e j a⟩) O fun c => h _
theorem polynomial_rings_mem_lem_442 {x : Bool → IsPolynomialRingsEqPred490 D.n ℝ} {S : Fin m → ℂ} (h : ArtinGaloisNs1958 I ζ x S) (j : Bool) (a : Λ.A) : Λ.U I.c₀ (x j) a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 S :=
  convex_measure_mem_lem_134 (G := ⟨fun j => Λ.U I.c₀ (x j), RingHom.id ℂ, x⟩) ⟨h, fun _ _ => rfl⟩ j a
theorem polynomial_rings_exists_lem_210 (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (z : IsArtinGaloisMemPred14 C ζ) (ok : G.ConvexMeasureSitesNs2 I ξ) {s : ℂ ≃+* ℂ} (fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i)) (j : Bool) :
    ∃ g, ∀ a, s (G.j (G.U j a)) = G.j (Λ.absDef_436 g (G.U j) a) := by
  obtain ⟨x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := ok.1.2 j
  have e := fx I.ζ
  rw [show G.j (ξ I.ζ) = ζ from ok.1.1] at e
  obtain ⟨u, mk⟩ := artin_galois_eq_lem_6502 D C ζ z s I.c₀ _ x1 _ x1 core_arithmetic_le_lem_5742 e fun c => by rw [← core_arithmetic_le_lem_5916 c]; exact fx _
  obtain ⟨g, -, h⟩ := Λ.galois_mem_lem_4 s _ _ u e mk
  exact ⟨g, fun a => by rw [ok.2 j a, CoreArithmeticNs428.absDef_436, ok.2 j]; exact h I.c₀ a.1 a.2⟩
theorem polynomial_rings_eq_lem_5760 {E F : Type} [CommRing E] [CommRing F] (φ : E →+* F) {X X' : ℕ} {y : Fin m → E} (h : Is I X y) (hX : X ≤ X') :
    Is I X' fun i => φ (y i) := by
  obtain ⟨⟨T, a, A, b, c, d⟩, e, f⟩ := h
  exact ⟨⟨T, a, A, b.trans hX, c, fun j => by simpa using congrArg φ (d j)⟩, fun t => ⟨(e t).1.imp fun c h => by
    simpa using congrArg φ h, fun c => by simpa using congrArg φ ((e t).2 c)⟩, fun t T a => by simpa using congrArg φ (f t T a)⟩
theorem polynomial_rings_eq_lem_1980 {y : IsPolynomialRingsEqPred490 D.n ℝ} {A B : ℝ} (h : ConvexMeasurePermNs D y A) (e : A ≤ B) : ConvexMeasurePermNs D y B :=
  let ⟨U, X, a, b, c, d, f⟩ := h; ⟨U, X, a, b, c, d, f.trans e⟩

end PureShimura.H.U
