import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.ArtinGalois.ArtinGaloisNs1920Iff160
import Proofs.CoreArithmetic.WMatrixLinearEq
set_option autoImplicit false

namespace UniformPoints2.ArtinGaloisNs1416.W
open IntermediateField Set UniformBounds ArtinGaloisNs1920
open UniformPoints2.W (CoreArithmeticNs1002 AbelianHeightsNs314)
open ArtinGaloisNs3042 (Over valDef_34)
open Fintype (card)
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)

theorem artin_galois_prop_of_val_lem_6 (abelian_heights_le_lem_94 : UniformPoints2.W.IsAbsExistsPred366) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (fix : UniformPoints2.W.ArtinGaloisStruct484) (s e B C : ℕ)
    (tb : (fun s B : ℕ => IsMatrixLinearEqPred320 fun k K σ _ _ _ _ _ => IsAlgClosed k → Uncountable k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → MatrixLinearNs100 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ UniformBounds.coreArithmeticDef_62 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, MatrixLinearNs1610 k x σ O b → O.valuation φ * valDef_34 O (U j) ^ J ≤ valDef_34 O (U i) ^ J * ht x O ^ g) (B + s) C)
    (artinGaloisDef_1432 : (fun s e : ℕ => UniformPoints2.W.IsPolynomialRingsPropPred60 s fun k K σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, CoreArithmeticNs1002 k x O b J → MatrixLinearNs1134 O π → polynomialRingsDef_1168 D (l * (2 * s + 1)) O π ∨
  ∃ r ≤ e * (2 * s + 1), ((IsPolynomialRingsExistsPred180 k O fun a => x (J a) / x b) → r = 0) ∧ ∃ g, ArtinGaloisNs636 D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ r * x b ^ (s + 4 * card σ * e) * IsDerivExistsPred14 D u ^ (m + 2 * e)) ≤ O.valuation g) s e)
    (emb : (fun s B : ℕ => UniformPoints2.W.IsPolynomialRingsPropPred60 s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, UniformBounds.coreArithmeticDef_62 k U = IsSubmoduleIffPred18 D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ UniformBounds.coreArithmeticDef_62 k x ^ B) (s + 4 * s * e) B)
    {N : ℕ} (hN : N = s ^ s * (s * (s * (e * (2 * s + 1))))) : UniformPoints2.W.IsPolynomialRingsPropPred60 s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ 2 ^ N * C + 1 + 2 * e := by
  intro k K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 cl IsSubmoduleAbsExistsPred82 ne M hM x l u x1 top matrix_linear_le_lem_2338 rel polynomial_rings_exists_lem_180 matrixDef_726
  have artinGaloisDef_1108 := artinGaloisDef_1432 k K fg σ z D polynomial_rings_iff_lem_218 cl IsSubmoduleAbsExistsPred82 ne M hM x l u x1 top matrix_linear_le_lem_2338 rel polynomial_rings_exists_lem_180 matrixDef_726
  have fx := fix s k K fg σ z D polynomial_rings_iff_lem_218 cl IsSubmoduleAbsExistsPred82 ne M hM x l u x1 top matrix_linear_le_lem_2338 rel polynomial_rings_exists_lem_180 matrixDef_726
  beta_reduce at artinGaloisDef_1108 fx ⊢
  have deriv_norm_integral_le_lem := (artin_galois_le_lem_3698 polynomial_rings_iff_lem_218.tb top).trans hM
  have r' : ∀ t, s ≤ t → MatrixLinearNs100 k t x := fun t h n a y b c => (rel n a y b c).imp fun A q => ⟨q.1, q.2.1.trans h, q.2.2⟩
  have n' : ∀ t, s ≤ t → IsPolynomialRingsExistsPred208 D t x := fun t h m a => (matrixDef_726 m a).imp fun g q => ⟨q.1, fun O o => (q.2 O o).mono (pow_le_pow_right' (artin_galois_le_lem_100 x O) h)⟩
  have em := emb k K fg σ z D polynomial_rings_iff_lem_218 cl IsSubmoduleAbsExistsPred82 ne M (hM.trans le_self_add) x l u x1 top matrix_linear_le_lem_2338 (r' _ le_self_add)
    ⟨polynomial_rings_exists_lem_180.1, polynomial_rings_exists_lem_180.2.1, polynomial_rings_exists_lem_180.2.2.1, fun b h => (polynomial_rings_exists_lem_180.2.2.2 b h).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b le_self_add) _)⟩ (n' _ le_self_add)
  beta_reduce at em
  have t := tb k K fg σ cl IsSubmoduleAbsExistsPred82 M (hM.trans le_add_self) x x1 top (r' _ le_add_self)
  by_contra! lt
  obtain ⟨a₀, e1⟩ := id x1
  choose ψ polynomial_rings_eq_lem_1186 U hU hψ using fun i : Fin (2 ^ N * C + 1) => em (i + 1 + 2 * e) (by omega) (s + 4 * card σ * e) (by gcongr)
  have : Nonempty (ValuationSubring K) := ⟨⊤⟩
  choose E hE using fun (J : σ → Fin M) i => matrix_linear_eq_lem_166 (abelian_heights_le_lem_94 k K fg σ z D polynomial_rings_iff_lem_218 _ x top s (x ∘ J) i x1 rel (range_comp_subset_range J x)).1
  obtain ⟨f, hf⟩ := sum_le_of_card_lem_18 (N := N) C (κ := (σ → Fin M) × σ × Fin s × Fin (e * (2 * s + 1))) (by
    have := a₀.pos
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hN]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left hM _).trans (Nat.pow_le_pow_right (by omega) deriv_norm_integral_le_lem)) (Nat.mul_le_mul_right _ deriv_norm_integral_le_lem))
    fun i q => CoreArithmeticNs3500 D x (s + 4 * card σ * e) (i + 1 + 2 * e) (ψ i) (Fin.append (fun a => ψ i * U i a) (0 : Fin s → K)) (E q.1 q.2.1 q.2.2.1) q.2.2.2
  have hV : ∀ i, Fin.append (fun a => ψ i * U i a) (0 : Fin s → K) ≠ 0 ∧ ∀ a, Fin.append (fun a => ψ i * U i a) (0 : Fin s → K) a ∈ UniformBounds.coreArithmeticDef_62 k x ^ (B + s) := fun i => ⟨fun q => by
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
  obtain ⟨i, j, mvpolyPolyAbsDef_78, g, hg⟩ := t (fun i => Fin.append (fun a => ψ (f i) * U (f i) a) 0) fun i => hV (f i)
  replace hf := hf i j
  replace mvpolyPolyAbsDef_78 := f.strictMono mvpolyPolyAbsDef_78
  beta_reduce at hf hg
  generalize f i = i, f j = j at hf mvpolyPolyAbsDef_78 hg
  obtain ⟨φ, schemesCurvesDef_408, hφ⟩ := hg (l * (g + 1))
  obtain ⟨δ, hδ⟩ : ∃ δ, (j : ℕ) + 1 + 2 * e = i + 1 + 2 * e + (δ + 1) := ⟨j - i - 1, by omega⟩
  have al : ∀ a, IsAlgebraic k (φ * (ψ j / ψ i) ^ (l * (g + 1)) * u ^ ((δ + 1) * (g + 1)) * x a) := fun a => fx (2 * s + 1) _ fun O b J π go un => by
    refine (artinGaloisDef_1108 (j + 1) j.1.succ_pos (by omega) O b J π go un).imp_right fun ⟨r, rR, abelianHeightsDef_526, g', g1, g2⟩ => ?_
    obtain ⟨pd, go⟩ := go
    have h := hφ O b pd
    obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_le_lem_86, t, o, d, -⟩ := pd
    obtain ⟨IsConvexMeasureLePred102, -, -, up, -⟩ := val_abs_ne_zero_lem_4 k K fg σ O t o d
    have a' := fun m g γ => (val_exists_lem_172 k K fg σ z D polynomial_rings_iff_lem_218 O IsConvexMeasureLePred102).2.1 _ o m g γ (up π un) (by rwa [Function.update_self])
    have wittSubspaceDef_448 := (val_abs_ne_zero_lem_4 k K fg σ O _ o (up π un)).2.1
    generalize Function.update t o π = v at a' wittSubspaceDef_448
    have hx : ∀ a, O.valuation (x a) ≤ O.valuation (x b) := fun a => (O.valuation_le_iff _ _).2 ⟨⟨_, mvpoly_poly_le_lem_86 a⟩, div_mul_cancel₀ _ matrix_linear_eq_lem_4104⟩
    have X : ht x O = O.valuation (x b) := le_antisymm (val_iff_lem_104 (by simpa only [e1, map_one] using hx a₀) hx) (val_le_lem_190 x O b)
    have hu := (a' _ _ _).1 (polynomial_rings_exists_lem_180.2.2.1 O IsConvexMeasureLePred102)
    beta_reduce at hu
    have polynomial_rings_lt_lem_158 : IsDerivExistsPred14 D v ≠ 0 := fun q => by
      rw [q, map_zero, zero_pow polynomial_rings_exists_lem_180.1.ne', mul_zero] at hu
      exact polynomial_rings_exists_lem_180.2.1 ((Valuation.zero_iff _).1 (le_zero_iff.1 hu))
    obtain ⟨ρ, lo, hi⟩ := IsCoreArithmeticEqPred2 (c := s + 4 * card σ * e) (m := i + 1 + 2 * e) (m' := j + 1 + 2 * e) (p := ψ i) (p' := ψ j) (U := Fin.append (fun a => ψ i * U i a) (0 : Fin s → K))
      (U' := Fin.append (fun a => ψ j * U j a) (0 : Fin s → K)) un wittSubspaceDef_448
      (fun w q => by simpa only [one_mul, pow_one] using (a' 1 (IsDerivExistsPred14 D w) 1).1 ⟨w, q, by rw [one_mul, pow_one]⟩) X (Finset.sup_le fun a _ => by
        refine Fin.addCases (fun a => ?_) (fun a => ?_) a
        · have := (a' _ _ _).1 (submodule_iff_lem_30.1 ((hU i).le (Submodule.subset_span (mem_range_self a))) O IsConvexMeasureLePred102)
          beta_reduce at this ⊢
          rw [Fin.append_left, map_mul, map_mul, map_mul, map_pow, map_pow, ← X]
          exact mul_le_mul' le_rfl this
        · beta_reduce
          rw [Fin.append_right, Pi.zero_apply, map_zero]
          exact zero_le) r
      ⟨π, un, fun w q => le_trans (by
        have := mul_le_mul' (le_refl (O.valuation (ψ j))) (g2 w q)
        simpa only [X, map_mul, map_pow, mul_assoc] using this) (artin_galois_le_of_submodule_sum_lem (p := ψ j) (U := U j) IsConvexMeasureLePred102.2
          (fun a => (congrArg _ (Fin.append_left (fun a => ψ j * U j a) (0 : Fin s → K) a).symm).trans_le (val_le_lem_300 O _ _)) ((hU j).ge (submodule_iff_lem_30.2 g1)))⟩ fun ρ p => by
      rcases go with coreArithmeticDef_570 | ⟨sub, o', mvpoly_poly_det_exists_lem_2⟩
      · exact absurd (p.trans_eq (abelianHeightsDef_526 coreArithmeticDef_570)) ρ.not_lt_zero
      · choose J' matrix_eq_zero_lem_168 using fun a => sub (mem_range_self a)
        obtain ⟨n, q⟩ := hE J' o' (show IsMvpolyPolyValNeZeroPred k O (x ∘ J') o' from (funext matrix_eq_zero_lem_168 : x ∘ J' = _) ▸ mvpoly_poly_det_exists_lem_2)
        have := congrFun hf (J', o', n, ⟨ρ, p.trans_le rR⟩)
        dsimp only at this
        rw [q] at this
        exact this.mp
    rw [X] at h hu
    rw [hδ] at lo
    rw [← mul_div_mul_right (ψ j) (ψ i) (pow_ne_zero ρ un.1)]
    exact coreArithmeticDef_72 matrix_linear_eq_lem_4104 polynomial_rings_lt_lem_158 (mul_ne_zero (polynomial_rings_eq_lem_1186 i) (pow_ne_zero ρ un.1)) (by rw [← e1]; exact mvpoly_poly_le_lem_86 a₀) (mvpoly_poly_le_lem_86 a) h lo hi hu
  have h0 := mul_ne_zero (mul_ne_zero schemesCurvesDef_408 (pow_ne_zero (l * (g + 1)) (div_ne_zero (polynomial_rings_eq_lem_1186 j) (polynomial_rings_eq_lem_1186 i)))) (pow_ne_zero ((δ + 1) * (g + 1)) polynomial_rings_exists_lem_180.2.1)
  exact polynomial_rings_iff_lem_218.tb.1.transcendental ne.some (mvpoly_poly_exists_of_ideal_prime_lem top x1 h0 al _)

theorem matrix_linear_prop_of_matrix_lem (tb : UniformPoints2.W.IsValExistsPred50) (artinGaloisDef_1432 : UniformPoints2.W.IsValExistsPred6) (emb : UniformPoints2.W.ArtinGaloisStruct224) (fix : UniformPoints2.W.ArtinGaloisStruct484) (abelian_heights_le_lem_94 : UniformPoints2.W.IsAbsExistsPred366) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) : UniformPoints2.W.IsPolynomialRingsLePred174 := by
  obtain ⟨convexMeasureDef_830, mvpolyPolyIdealDef_116, tb⟩ := tb
  obtain ⟨cG, mvpoly_poly_eq_lem_222, artinGaloisDef_1432⟩ := artinGaloisDef_1432
  obtain ⟨IsSumEqPred54, pE, emb⟩ := emb
  refine ⟨_, fun s => ?_, fun s => artin_galois_prop_of_val_lem_6 abelian_heights_le_lem_94 val_exists_lem_172 val_abs_ne_zero_lem_4 fix s _ _ _ (tb _) (artinGaloisDef_1432 s) (emb _) rfl⟩
  have e : AbelianHeightsNs314 7 10000 s (cG s) := AbelianHeightsNs314.mono (mvpoly_poly_eq_lem_222 s)
  have a : AbelianHeightsNs314 7 10010 s (s + 4 * s * cG s) := .add .coreArithmeticDef_56 (.mul (.mul .abelian_heights_le_lem_14 .coreArithmeticDef_56) e.mono)
  have b : AbelianHeightsNs314 7 20020 s (IsSumEqPred54 (s + 4 * s * cG s) + s) := .add (AbelianHeightsNs314.matrix_linear_exists_lem_20 (pE _) a).mono .coreArithmeticDef_56
  have c : AbelianHeightsNs314 7 100020020 s (convexMeasureDef_830 (IsSumEqPred54 (s + 4 * s * cG s) + s)) := (AbelianHeightsNs314.matrix_linear_exists_lem_20 (mvpolyPolyIdealDef_116 _) b).mono
  have n : AbelianHeightsNs314 7 10010 s (2 ^ (s ^ s * (s * (s * (cG s * (2 * s + 1)))))) :=
    .pow .abelian_heights_le_lem_14 (.mul (.pow .coreArithmeticDef_56 .coreArithmeticDef_56) (.mul .coreArithmeticDef_56 (.mul .coreArithmeticDef_56 (.mul e.mono (.computable_eq_lem_30 (.mul .abelian_heights_le_lem_14 .coreArithmeticDef_56))))))
  exact AbelianHeightsNs314.mono (j := 100020030) (.add (.computable_eq_lem_30 (.mul n.mono c.mono)) (.mul .abelian_heights_le_lem_14 e.mono))

end UniformPoints2.ArtinGaloisNs1416.W
