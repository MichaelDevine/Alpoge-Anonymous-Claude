import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.ArtinGalois.ArtinGaloisNs1920Iff160
set_option autoImplicit false

namespace UniformPoints2.ArtinGaloisNs1920
open IntermediateField Set UniformBounds
open ArtinGaloisNs3042 (Over valDef_34)
open Fintype (card)
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)

theorem artin_galois_prop_of_val_lem_6 (artin_galois_eq_lem_6502 : UniformPoints2.IsPolynomialRingsExistsPred170) (core_arithmetic_eq_lem_4714 : UniformPoints2.IsMvpolyPolyTotDegIffPred) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (fix : UniformPoints2.ArtinGaloisStruct484) (s e B C : ℕ)
    (tb : (fun s B : ℕ => IsMatrixLinearEqPred320 fun k K σ _ _ _ _ _ => IsAlgClosed k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → MatrixLinearNs100 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ UniformBounds.coreArithmeticDef_62 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, MatrixLinearNs1610 k x σ O b → O.valuation φ * valDef_34 O (U j) ^ J ≤ valDef_34 O (U i) ^ J * ht x O ^ g) (B + s) C)
    (artinGaloisDef_1432 : (fun s e : ℕ => IsPolynomialRingsPropPred60 s fun k _ σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, MatrixLinearNs1610 k x σ O b → (IsPolynomialRingsExistsPred180 k O fun a => x (J a) / x b) → MatrixLinearNs1134 O π → polynomialRingsDef_1168 D (l * (2 * s + 1)) O π ∨
  ∃ g, ArtinGaloisNs636 D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧ O.valuation (x b ^ (s + 4 * card σ * e) * (IsDerivExistsPred14 D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g) s e)
    (emb : (fun s B : ℕ => IsPolynomialRingsPropPred60 s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, UniformBounds.coreArithmeticDef_62 k U = IsSubmoduleIffPred18 D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ UniformBounds.coreArithmeticDef_62 k x ^ B) (s + 4 * s * e) B) :
    IsPolynomialRingsPropPred60 s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ C + 1 + 2 * e := by
  intro k K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 cl ne M hM x l u x1 top matrix_linear_le_lem_2338 rel polynomial_rings_exists_lem_180 matrixDef_726
  have artinGaloisDef_1108 := artinGaloisDef_1432 k K fg σ z D polynomial_rings_iff_lem_218 cl ne M hM x l u x1 top matrix_linear_le_lem_2338 rel polynomial_rings_exists_lem_180 matrixDef_726
  have fx := fix s k K fg σ z D polynomial_rings_iff_lem_218 cl ne M hM x l u x1 top matrix_linear_le_lem_2338 rel polynomial_rings_exists_lem_180 matrixDef_726
  beta_reduce at artinGaloisDef_1108 fx ⊢
  have deriv_norm_integral_le_lem := (artin_galois_le_lem_3698 polynomial_rings_iff_lem_218.tb top).trans hM
  have r' : ∀ t, s ≤ t → MatrixLinearNs100 k t x := fun t h n a y b c => (rel n a y b c).imp fun A q => ⟨q.1, q.2.1.trans h, q.2.2⟩
  have n' : ∀ t, s ≤ t → IsPolynomialRingsExistsPred208 D t x := fun t h m a => (matrixDef_726 m a).imp fun g q => ⟨q.1, fun O o => (q.2 O o).mono (pow_le_pow_right' (artin_galois_le_lem_100 x O) h)⟩
  have em := emb k K fg σ z D polynomial_rings_iff_lem_218 cl ne M (hM.trans le_self_add) x l u x1 top matrix_linear_le_lem_2338 (r' _ le_self_add)
    ⟨polynomial_rings_exists_lem_180.1, polynomial_rings_exists_lem_180.2.1, polynomial_rings_exists_lem_180.2.2.1, fun b h => (polynomial_rings_exists_lem_180.2.2.2 b h).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b le_self_add) _)⟩ (n' _ le_self_add)
  beta_reduce at em
  have t := tb k K fg σ cl M (hM.trans le_add_self) x x1 top (r' _ le_add_self)
  by_contra! lt
  choose ψ polynomial_rings_eq_lem_1186 U hU hψ using fun i : Fin (C + 1) => em (i + 1 + 2 * e) (by omega) (s + 4 * card σ * e) (by gcongr)
  obtain ⟨i, j, mvpolyPolyAbsDef_78, g, hg⟩ := t (fun i => Fin.append (fun a => ψ i * U i a) 0) fun i => ⟨fun q => by
    obtain ⟨g, matrixLinearDef_936, hg⟩ := n' (s + 4 * card σ * e) le_self_add (i + 1 + 2 * e) (by omega)
    refine matrixLinearDef_936 ((Submodule.span_le (p := ⊥)).2 (range_subset_iff.2 fun a => ?_) ((hU i).ge (submodule_iff_lem_30.2 hg)))
    exact (mul_eq_zero.1 ((Fin.append_left (fun a => ψ i * U i a) (0 : Fin s → K) a).symm.trans (congrFun q _))).resolve_left (polynomial_rings_eq_lem_1186 i), fun a => by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · beta_reduce
      rw [Fin.append_left]
      exact tensorPower x1 B s (hψ i a)
    · beta_reduce
      rw [Fin.append_right]
      exact zero_mem _⟩
  obtain ⟨φ, schemesCurvesDef_408, hφ⟩ := hg (l * (g + 1))
  obtain ⟨δ, hδ⟩ : ∃ δ, (j : ℕ) + 1 + 2 * e = i + 1 + 2 * e + (δ + 1) := ⟨j - i - 1, by omega⟩
  obtain ⟨a₀, e1⟩ := id x1
  have al : ∀ a, IsAlgebraic k (φ * (ψ j / ψ i) ^ (l * (g + 1)) * u ^ ((δ + 1) * (g + 1)) * x a) := fun a => fx (2 * s + 1) _ fun O b π pd un => by
    obtain ⟨J, coreArithmeticDef_570⟩ := (artin_galois_eq_lem_6502 k K fg σ z D polynomial_rings_iff_lem_218 _ x top cl x1 matrix_linear_le_lem_2338).1 O b pd
    refine (artinGaloisDef_1108 (j + 1) j.1.succ_pos (by omega) O b J π pd coreArithmeticDef_570 un).imp_right fun ⟨g', g1, g2⟩ => ?_
    have h := hφ O b pd
    obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_le_lem_86, t, o, d, -⟩ := pd
    have IsConvexMeasureLePred102 := (val_abs_ne_zero_lem_4 k K fg σ O t o d).1
    obtain ⟨polynomial_rings_lt_lem_158, a', -⟩ := core_arithmetic_eq_lem_4714 k K fg σ z D polynomial_rings_iff_lem_218 O _ IsConvexMeasureLePred102.2 coreArithmeticDef_570
    have hx : ∀ a, O.valuation (x a) ≤ O.valuation (x b) := fun a => (O.valuation_le_iff _ _).2 ⟨⟨_, mvpoly_poly_le_lem_86 a⟩, div_mul_cancel₀ _ matrix_linear_eq_lem_4104⟩
    have X : ht x O = O.valuation (x b) := le_antisymm (val_iff_lem_104 (by simpa only [e1, map_one] using hx a₀) hx) (val_le_lem_190 x O b)
    have hu := (a' _ _ _).1 (polynomial_rings_exists_lem_180.2.2.1 O IsConvexMeasureLePred102)
    beta_reduce at hu
    rw [X] at h hu
    rw [hδ] at g2
    refine coreArithmeticDef_72 (c := s + 4 * card σ * e) (m := i + 1 + 2 * e) matrix_linear_eq_lem_4104 polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem_1186 i) (by rw [← e1]; exact mvpoly_poly_le_lem_86 a₀) (mvpoly_poly_le_lem_86 a) h (le_trans (by rw [map_mul, map_mul _ (ψ j)]; exact mul_le_mul' le_rfl g2)
      (artin_galois_le_of_submodule_sum_lem (p := ψ j) (U := U j) IsConvexMeasureLePred102.2 (fun a => ?_) ((hU j).ge (submodule_iff_lem_30.2 g1)))) (Finset.sup_le fun a _ => ?_) hu
    · exact (congrArg _ (Fin.append_left (fun a => ψ j * U j a) (0 : Fin s → K) a).symm).trans_le (val_le_lem_300 O _ _)
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · have := (a' _ _ _).1 (submodule_iff_lem_30.1 ((hU i).le (Submodule.subset_span (mem_range_self a))) O IsConvexMeasureLePred102)
        beta_reduce at this ⊢
        rw [Fin.append_left, map_mul, map_mul, map_mul, map_pow, map_pow, ← X]
        exact mul_le_mul' le_rfl this
      · beta_reduce
        rw [Fin.append_right, Pi.zero_apply, map_zero]
        exact zero_le
  have h0 := mul_ne_zero (mul_ne_zero schemesCurvesDef_408 (pow_ne_zero (l * (g + 1)) (div_ne_zero (polynomial_rings_eq_lem_1186 j) (polynomial_rings_eq_lem_1186 i)))) (pow_ne_zero ((δ + 1) * (g + 1)) polynomial_rings_exists_lem_180.2.1)
  exact polynomial_rings_iff_lem_218.tb.1.transcendental ne.some (mvpoly_poly_exists_of_ideal_prime_lem top x1 h0 al _)

theorem matrix_linear_prop_of_matrix_lem (artin_galois_eq_lem_6502 : UniformPoints2.IsPolynomialRingsExistsPred170) (core_arithmetic_eq_lem_4714 : UniformPoints2.IsMvpolyPolyTotDegIffPred) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (coreArithmeticDef_926 : SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14) : UniformPoints2.IsPolynomialRingsEqPred248 := by
  rintro ⟨convexMeasureDef_830, mvpolyPolyIdealDef_116, tb⟩ ⟨cG, mvpoly_poly_eq_lem_222, artinGaloisDef_1432⟩ ⟨IsSumEqPred54, pE, emb⟩ fix
  have ad := fun f g a b => ((coreArithmeticDef_926 f g).2 a b).1
  have mu := fun f g a b => ((coreArithmeticDef_926 f g).2 a b).2.1
  have i0 : Computable fun s : ℕ => s := Computable.id
  exact ⟨_, ad _ _ (ad _ _ (mvpolyPolyIdealDef_116.comp (ad _ _ (pE.comp (ad _ _ i0 (mu _ _ (mu _ _ (.const 4) i0) mvpoly_poly_eq_lem_222))) i0)) (.const 1)) (mu _ _ (.const 2) mvpoly_poly_eq_lem_222), 
    fun s => artin_galois_prop_of_val_lem_6 artin_galois_eq_lem_6502 core_arithmetic_eq_lem_4714 val_abs_ne_zero_lem_4 fix s _ _ _ (tb _) (artinGaloisDef_1432 s) (emb _)⟩

end UniformPoints2.ArtinGaloisNs1920
