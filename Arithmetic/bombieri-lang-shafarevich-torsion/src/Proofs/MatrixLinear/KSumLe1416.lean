import Proofs.ArtinGalois.KSchemesCurvesNs450
import Proofs.PolynomialRings.KMvpolyPolyAbs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.K
open MvPolynomial Module
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)
open ArtinGaloisNs3042.D ArtinGaloisNs3042.PolynomialRingsNs1896 Set
open IntermediateField (adjoin subset_adjoin)
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω]
theorem sum_le_lem_1416 (Φ : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (η : Fin N → Ω) (O : ValuationSubring Ω) (hO : Over ArtinGaloisStruct462 O) (r : Ω) (B : O.ValueGroup)
    (h : ∀ i, O.valuation (r * Φ.matrix_linear_exists_lem_20 (artinGaloisDef_8 η) i) ≤ B) (s : Fin N) {j : ℕ} (hj : j ≤ Φ.d) : O.valuation (r * η s ^ j) ≤ B := by
  obtain ⟨m, q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := PolynomialRingsNs.mvpoly_poly_sum_exists_lem Φ.F Φ.d Φ.hom Φ.prop_fld_1726
  obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (artinGaloisDef_8 η i)
  change valDef_34 O (artinGaloisDef_8 η) = _ at e
  have MatrixLinearNs328 : 1 ≤ valDef_34 O (artinGaloisDef_8 η) := (map_one O.valuation).ge.trans (val_le_lem_300 O (artinGaloisDef_8 η) 0)
  have k : O.valuation (r * aeval (artinGaloisDef_8 η) (∑ l, q i l * Φ.F l)) ≤ valDef_34 O (artinGaloisDef_8 η) ^ m * B := by
    rw [map_sum, Finset.mul_sum]
    refine O.valuation.map_sum_le fun l _ => ?_
    rw [map_mul (aeval _), mul_left_comm, map_mul]
    exact mul_le_mul' ((artin_galois_prop_of_mvpoly_poly_lem_138 _ (witt_subspace_eq_lem_336 i l).totalDegree_le O hO).trans_eq (by rw [max_eq_right MatrixLinearNs328])) (h l)
  rw [core_arithmetic_exists_lem_182, map_pow, aeval_X, map_mul, map_pow, ← e, pow_add, mul_left_comm] at k
  rw [map_mul, map_pow]
  exact (mul_le_mul' le_rfl ((pow_le_pow_left' (val_le_lem_300 O (artinGaloisDef_8 η) s.succ) j).trans (pow_le_pow_right' MatrixLinearNs328 hj))).trans
    (le_of_mul_le_mul_left k (pow_pos (zero_lt_one.trans_le MatrixLinearNs328) m))
theorem finrank_le_of_val_lem {κ : Type} [Field κ] [Algebra κ Ω] {x y u : Ω} (hx : Transcendental κ x) (hy : y ≠ 0) {d : ℕ}
    (h : ∀ O : ValuationSubring Ω, Over κ O → ∀ j ≤ d, O.valuation (y * x ^ j) ≤ max 1 (O.valuation u)) :
    d ≤ (adjoin κ (range ![u])).relfinrank (adjoin κ (range ![u] ∪ range fun j : Fin (d + 1) => y * x ^ (j : ℕ))) := by
  obtain ⟨c, hc⟩ := mvpoly_poly_finrank_exists_lem (k := κ) ![u] (fun j : Fin (d + 1) => y * x ^ (j : ℕ)) fun O hO =>
    Finset.sup_le fun j _ => (h O hO j j.is_le).trans (max_le_max le_rfl (val_le_lem_300 O ![u] 0))
  generalize (adjoin κ (range ![u])).relfinrank (adjoin κ (range ![u] ∪ range fun j : Fin (d + 1) => y * x ^ (j : ℕ))) = Δ at hc ⊢
  have li : LinearIndependent κ fun n : ℕ => x ^ n := by
    simpa [Function.comp_def] using (Polynomial.basisMonomials κ).linearIndependent.map' (Polynomial.aeval x).toLinearMap
      (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hx))
  have key : ∀ a, (a + 1) * d ≤ Δ * (a + 1 + c + 1) := fun a => by
    have sqrtNormIntegralDef := (li.comp (fun p : Fin (a + 1) × Fin d => (finProdFinEquiv p : ℕ))
      (Fin.val_injective.comp finProdFinEquiv.injective)).map' (LinearMap.mulLeft κ (y ^ (a + 1)))
        (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (pow_ne_zero _ hy)))
    have := (rank_span sqrtNormIntegralDef).ge.trans ((Submodule.rank_mono (Submodule.span_mono (by
      rintro _ ⟨⟨p, j⟩, rfl⟩
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le p.is_le
      refine ⟨X j.castSucc * X (Fin.last d) ^ (p : ℕ) * X 0 ^ e, ((totalDegree_mul _ _).trans (add_le_add
        (totalDegree_mul _ _) le_rfl)).trans (by simp only [totalDegree_X, totalDegree_X_pow]; omega), ?_⟩
      simp only [Function.comp, LinearMap.mulLeft_apply, map_mul, map_pow, aeval_X, finProdFinEquiv_apply_val,
        Fin.val_castSucc, Fin.val_last, Fin.val_zero]
      rw [show y ^ (a + 1) = y ^ (p + e + 1) by rw [← he]]; ring))).trans (hc (a + 1)))
    rw [Cardinal.mk_range_eq _ sqrtNormIntegralDef.injective, Cardinal.mk_fintype, Nat.cast_le, Nat.choose_one_right] at this
    simpa using this
  have := key (Δ * (c + 1))
  by_contra! n
  nlinarith [Nat.mul_le_mul_left (Δ * (c + 1) + 1) n]
theorem matrix_linear_eq_lem_7916 (int : CoreArithmeticNs1416) : IsArtinGaloisExistsPred578 := fun N => by
  classical
  obtain ⟨c, int⟩ := int (Fin N ⊕ Fin N) (Fin N ⊕ Fin N)
  refine ⟨(c + 1) * Fintype.card (Fin N ⊕ Fin N), fun T S Φ Ω _ _ _ ξ η E h d n t m al polynomial_rings_mem_lem_312 ⟨l₀, h₀⟩ => ?_⟩
  have fr : ∀ i, Φ.matrix_linear_exists_lem_20 (artinGaloisDef_8 η) i = artinGaloisDef_8 (arithmeticAction Φ η) i * den Φ η := fun i => by
    cases i using Fin.cases
    exacts [(one_mul _).symm, (div_mul_cancel₀ _ n).symm]
  have witt_subspace_eq_lem_2366 : range (arithmeticAction Φ η) ⊆ core_arithmetic_eq_lem_154 (range η) := range_subset_iff.2 fun l => matrix_linear_subset_lem_32
    (mvpoly_poly_abs_ne_zero_lem_6 (a := η) (fun s => subset_adjoin _ _ (mem_range_self s)) (fun _ => Φ) 0 1 l)
  generalize arithmeticAction Φ η = ζ at t polynomial_rings_mem_lem_312 h₀ fr witt_subspace_eq_lem_2366
  obtain ⟨A, -, hA⟩ := (toFinite {A : Set (Fin N) | ¬ range ζ ⊆ core_arithmetic_eq_lem_154 (range ξ ∪ ζ '' A)}).exists_le_maximal (a := ∅)
    fun k => h₀ (matrix_linear_iff_lem_780.1 (by simpa using k (mem_range_self l₀)))
  obtain ⟨l, hl⟩ := not_forall.1 (mt range_subset_iff.2 hA.1)
  have h1 : range ζ ⊆ core_arithmetic_eq_lem_154 (range ξ ∪ ζ '' insert l A) := by_contra fun k =>
    hl (polynomial_rings_iff_lem_288 _ (.inr ⟨l, hA.2 k (subset_insert _ _) (mem_insert _ _), rfl⟩))
  obtain ⟨s, hs⟩ : ∃ s, η s ∉ core_arithmetic_eq_lem_154 (E ∪ ζ '' A) := not_forall.1 fun k => hl (artin_galois_subset_lem_14 (union_subset
    (fun x hx => matrix_linear_subset_lem_88 subset_union_left (matrix_linear_iff_lem_780.2 (al x hx))) (subset_union_right.trans (polynomial_rings_iff_lem_288 _)))
      (artin_galois_subset_lem_14 (range_subset_iff.2 k) (witt_subspace_eq_lem_2366 (mem_range_self l))))
  have hx : Transcendental (adjoin ArtinGaloisStruct462 (E ∪ ζ '' A)) (η s) := fun k =>
    hs (matrix_linear_iff_lem_780.2 (IntermediateField.isAlgebraic_adjoin_iff.1 k))
  have core_arithmetic_eq_lem_15772 : E ≤ adjoin ArtinGaloisStruct462 (E ∪ ζ '' A) := fun x hx => subset_adjoin _ _ (.inl hx)
  obtain ⟨e, e1, e2⟩ : ∃ e : Fin N ⊕ Fin N → Fin N ⊕ Fin N, range (Sum.elim ξ ζ) ⊆ core_arithmetic_eq_lem_154 (range (Sum.elim ξ ζ ∘ e)) ∧
      ∀ i, Sum.elim ξ ζ (e i) ∈ adjoin ArtinGaloisStruct462 (E ∪ ζ '' A) ∨ Sum.elim ξ ζ (e i) = ζ l := by
    refine ⟨Sum.map id fun i => if i ∈ A then i else l, ?_, ?_⟩
    · rw [Sum.elim_comp_map, Sum.elim_range, Sum.elim_range]
      refine union_subset (subset_union_left.trans (polynomial_rings_iff_lem_288 _)) (h1.trans (matrix_linear_subset_lem_88 (union_subset_union_right _ ?_)))
      rintro _ ⟨i, rfl | hi, rfl⟩
      · exact ⟨i, by simp⟩
      · exact ⟨i, by simp [hi]⟩
    · rintro (i | i)
      · exact .inl (core_arithmetic_eq_lem_15772 (m i))
      · by_cases k : i ∈ A
        · exact .inl (subset_adjoin _ _ (.inr ⟨i, k, by simp [k]⟩))
        · exact .inr (by simp [k])
  generalize adjoin ArtinGaloisStruct462 (E ∪ ζ '' A) = κ at hx core_arithmetic_eq_lem_15772 e2
  obtain ⟨r, -, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := int T S Ω _ e 1 h d t (fun i => matrix_linear_iff_lem_780.1 (e1 ⟨i, rfl⟩)) (by simp) (by simp)
  have CoreArithmeticNs646 : 0 < T ^ (c + 1) := by positivity
  have D1 : T ^ c ≤ T ^ (c + 1) := polynomial_rings_le_lem_388 h (by omega)
  have D2 : T ≤ T ^ (c + 1) := Nat.le_self_pow (by omega) T
  rw [pow_mul]
  generalize T ^ (c + 1) = D at CoreArithmeticNs646 D1 D2
  haveI : IsScalarTower ArtinGaloisStruct462 (adjoin κ (range ![ζ l ^ D])) Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨f1, f2⟩ := finrank_card_le_of_mvpoly_poly_lem CoreArithmeticNs646 (fun q a => (d q a).trans D2) (fun i => X (e i) ^ D) (fun i => (totalDegree_X_pow _ _).le) t
    (fun i => matrix_linear_iff_lem_780.1 (artin_galois_subset_lem_14 (range_subset_iff.2 fun a => matrix_linear_iff_lem_780.2 (IsAlgebraic.of_pow CoreArithmeticNs646 (matrix_linear_iff_lem_780.1
      (polynomial_rings_iff_lem_288 _ (mem_range.2 ⟨a, by simp⟩))))) (e1 ⟨i, rfl⟩))) (adjoin κ (range ![ζ l ^ D])) fun a => by
      rw [map_pow, aeval_X]
      rcases e2 a with k | k
      · exact ⟨⟨_, IntermediateField.algebraMap_mem _ (⟨_, pow_mem k D⟩ : κ)⟩, rfl⟩
      · exact ⟨⟨_, subset_adjoin _ _ (mem_range_self (f := ![ζ l ^ D]) 0)⟩, by rw [k]; rfl⟩
  refine (finrank_le_of_val_lem (u := ζ l ^ D) hx (div_ne_zero r2 n) fun O hO j hj => ?_).trans (le_trans ?_ f2)
  · have o : Over ArtinGaloisStruct462 O := fun a => hO (algebraMap ArtinGaloisStruct462 κ a)
    have v1 : max 1 (valDef_34 O (Sum.elim ξ ζ ∘ e)) ^ T ^ c ≤ max 1 (O.valuation (ζ l ^ D)) := by
      refine (pow_le_pow_left' (b := max 1 (O.valuation (ζ l))) (max_le (le_max_left _ _) (Finset.sup_le fun a _ => ?_)) _).trans
        ((pow_le_pow_right' (le_max_left _ _) D1).trans ?_)
      · rcases e2 a with k | k
        · exact le_max_of_le_left ((O.valuation_le_one_iff _).2 (hO ⟨_, k⟩))
        · exact le_max_of_le_right (congrArg O.valuation k).le
      · rcases le_total 1 (O.valuation (ζ l)) with k | k <;> simp [k]
    refine sum_le_lem_1416 Φ η O o _ _ (fun i => le_trans ?_ v1) s hj
    rw [fr, mul_comm (artinGaloisDef_8 ζ i), ← mul_assoc, div_mul_cancel₀ _ n]
    cases i using Fin.cases
    · simpa [artinGaloisDef_8] using matrix_linear_le_lem_1950 O o
    · exact matrix_linear_le_lem_238 (.inr _) O o
  · rw [IntermediateField.relfinrank_eq_finrank_of_le (IntermediateField.adjoin.mono _ _ _ subset_union_left)]
    refine IntermediateField.finrank_le_of_le_right ?_
    have witt_subspace_eq_lem_2366 : ∀ i, Sum.elim ξ ζ i ∈ ((adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ))).restrictScalars
      κ).restrictScalars ArtinGaloisStruct462 := fun i => (IntermediateField.mem_restrictScalars ArtinGaloisStruct462).2
        ((IntermediateField.mem_restrictScalars κ).2 (subset_adjoin _ _ (mem_range_self i)))
    generalize adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ)) = G at witt_subspace_eq_lem_2366
    have h_mem_hyp_1502 : ∀ i, η i ∈ (G.restrictScalars κ).restrictScalars ArtinGaloisStruct462 := fun i => sup_le (fun x hx =>
      (G.restrictScalars κ).algebraMap_mem ⟨x, core_arithmetic_eq_lem_15772 hx⟩) (IntermediateField.adjoin_le_iff.2
        (range_subset_iff.2 fun a => witt_subspace_eq_lem_2366 (.inr a))) (polynomial_rings_mem_lem_312 i)
    exact fun x hx => (IntermediateField.adjoin_le_iff (T := G.restrictScalars κ)).2 (union_subset
      (fun y hy => G.algebraMap_mem ⟨y, subset_adjoin _ _ hy⟩) (range_subset_iff.2 fun j => mul_mem (S := IntermediateField ArtinGaloisStruct462 Ω)
        (div_mem (polynomial_rings_mem_of_mvpoly_poly_lem_102 (fun a => witt_subspace_eq_lem_2366 (e a)) r) (by rw [den, ← ideal_eq_zero_lem_10]; exact polynomial_rings_mem_of_mvpoly_poly_lem_102 h_mem_hyp_1502 _)) (pow_mem (h_mem_hyp_1502 s) _))) hx

end ArtinGaloisNs2890.K
