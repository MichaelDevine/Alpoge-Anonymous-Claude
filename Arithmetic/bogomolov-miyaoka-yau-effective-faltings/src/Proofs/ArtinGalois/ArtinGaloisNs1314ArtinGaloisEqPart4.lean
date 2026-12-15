import Proofs.ArtinGalois.ArtinGaloisNs1314SuppIff4
import Proofs.ArtinGalois.ArtinGaloisNs2IdealAbsExists
import Proofs.ArtinGalois.ArtinGaloisNs2ArtinGaloisIff
import Proofs.ArtinGalois.ArtinGaloisNs2MvpolyPolyIdeal

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

open ArtinGaloisNs302 (mvpolyPolyIdealDef_2)

namespace CoreArithmeticNs82

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S}
  {P : Finset S.CoreArithmeticNs3758} {t : Ω} {b : ArtinGaloisDefsNs6 L t} {ε : F} {β : S.CoreArithmeticNs3758} {V : ValuationSubring F}

theorem artin_galois_eq_lem_852 (hM : CoreArithmeticNs2878 b.1 M) (hP : P ⊆ S.convexMeasureDef_14) (hε : ε = 1 ∨ ε = -1) (β : S.CoreArithmeticNs3758) :
    M.v β.1 (mvpolyPolyIdealDef_2 M P ε β) = 1 := by
  unfold mvpolyPolyIdealDef_2
  split_ifs with h
  exacts [ArtinGaloisNs6.artin_galois_eq_lem_6396 hM (ArtinGaloisNs6.artin_galois_mem_lem_1112 hP h) hε, map_one _]

theorem artin_galois_ne_zero_lem_142 (hM : CoreArithmeticNs2878 b.1 M) (β : S.CoreArithmeticNs3758) : M.v β.1 (matrixDef_400 M P β) = 1 := by
  unfold matrixDef_400
  split_ifs
  exacts [ArtinGaloisNs6.artin_galois_eq_lem_1302 hM β, map_one _]

theorem artin_galois_ne_zero_lem_414 (hM : CoreArithmeticNs2878 b.1 M) (β : S.CoreArithmeticNs3758) : matrixDef_400 M P β ≠ 0 := fun h => by simpa [h] using artin_galois_ne_zero_lem_142 (P := P) hM β

theorem artin_galois_mem_lem_318 (hM : CoreArithmeticNs2878 b.1 M) (hε : ε = 1 ∨ ε = -1) (h : ArtinGaloisNs1958 M P β V) : mvpolyPolyIdealDef_2 M P ε β / matrixDef_400 M P β ∈ V := by
  have h0 := artin_galois_ne_zero_lem_414 (P := P) hM β
  have h1 := h.2
  simp only [mvpolyPolyIdealDef_2, matrixDef_400, ArtinGaloisNs6.artin_galois_iff_lem_32] at h0 h1 ⊢
  split_ifs at h0 h1 ⊢
  · rw [add_div, div_self h0, mul_div_assoc]
    exact add_mem V.one_mem (mul_mem (h.1 _ (ArtinGaloisNs6.artin_galois_le_lem_1368 M β hε)) h1)
  · exact h1

omit [Algebra L Ω] in
theorem abs_mem_lem_8 : 0 ∈ M.CoreArithmeticNs16 β := ⟨fun _ _ => .inl rfl, by simp, by simp⟩

variable [hF : MatrixLinearNs232 Ω F]

theorem combinatoricsGraphDef_72 (k : ArtinGaloisNs206) (a : F) : {x : Place Ω F | ¬x.suppSumProdDef 0 a}.Finite := by
  by_cases h : a = 0
  · exact Set.finite_empty.subset fun x hx => hx (.inl h)
  · exact (k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_6160 Ω F a h).subset fun x hx h0 => hx (.inr h0.ge)

theorem val_le_lem_304 (k : ArtinGaloisNs206) (hM : CoreArithmeticNs2878 b.1 M) (h : ArtinGaloisNs1958 M P β V) :
    V.valuation (matrixDef_400 M P β) ≤ max (V.valuation (mvpolyPolyIdealDef_2 M P 1 β)) (V.valuation (mvpolyPolyIdealDef_2 M P (-1) β)) := by
  have := hF.val_fld_5046
  have h0 : (2 : F) ≠ 0 := by simpa [map_ofNat] using (map_ne_zero (algebraMap Ω F)).2 two_ne_zero
  have h2 : (2 : F)⁻¹ ∈ V := by
    simpa [map_ofNat] using h.1 (algebraMap Ω F (algebraMap L Ω 2⁻¹)) ⟨fun x _ => x.artin_galois_eq_lem_1500 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_270 _,
      (hM.ext _ _).trans_le (b.artin_galois_exists_lem_4 _), (hM.ext _ _).trans_le (b.artin_galois_exists_lem_4 _)⟩
  have e : matrixDef_400 M P β = 2⁻¹ * (mvpolyPolyIdealDef_2 M P 1 β + mvpolyPolyIdealDef_2 M P (-1) β) := by
    unfold matrixDef_400 mvpolyPolyIdealDef_2
    split_ifs <;> field_simp <;> ring
  rw [e, map_mul]
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 h2)).trans (V.valuation.map_add _ _)

theorem mvpoly_poly_eq_lem_28 (o : CoreArithmeticNs14) (hB : CoreArithmeticValuesNs L t) (hM : CoreArithmeticNs2878 b.1 M) (G : S.CoreArithmeticNs3758 → F) (k : S.CoreArithmeticNs3758 → ℕ)
    (h : ∀ ε : F, ε = 1 ∨ ε = -1 → AbsStruct16 M (fun β => G β * mvpolyPolyIdealDef_2 M P ε β ^ k β) ∧
      ∀ i, S.d i + 2 < artinGaloisDef_464 M (fun β => G β * mvpolyPolyIdealDef_2 M P ε β ^ k β) i) : ∃ J : Finset F,
    (∀ a ∈ J, ∃ ε, (ε = 1 ∨ ε = -1) ∧ a ∈ IsAbsMemPred10 M fun β => G β * mvpolyPolyIdealDef_2 M P ε β ^ k β) ∧
      ∀ β V, ArtinGaloisNs1958 M P β V → J.sup V.valuation = V.valuation (G β * matrixDef_400 M P β ^ k β) := by
  obtain ⟨X⟩ := o.k.zmod_eq_of_lin_indep_lem_2 (Ω := Ω) (F := F)
  choose s h1 h2 using fun ε hε => o.span L Ω F t hB X b S M hM _ (h ε hε).1 (h ε hε).2
  refine ⟨s 1 (.inl rfl) ∪ s (-1) (.inr rfl), fun a ha => (Finset.mem_union.1 ha).elim
    (fun ha => ⟨_, .inl rfl, h1 _ _ a ha⟩) fun ha => ⟨_, .inr rfl, h1 _ _ a ha⟩, fun β V hV => ?_⟩
  have e : ∀ ε hε, (s ε hε).sup V.valuation = V.valuation (G β) * V.valuation (mvpolyPolyIdealDef_2 M P ε β) ^ k β := fun ε hε => by
    obtain ⟨a, a1, a2, a3, -⟩ := h2 ε hε β
    rw [← map_pow, ← map_mul]
    exact le_antisymm (Finset.sup_le fun a ha => (val_le_lem_4 V ((h ε hε).1.ne β)).2 (hV.1 _ (h1 ε hε a ha β)))
      (((val_le_lem_4 V a2).2 (hV.1 _ a3)).trans (Finset.le_sup a1))
  have le := fun ε hε => (val_le_lem_4 V (artin_galois_ne_zero_lem_414 hM β)).2 (artin_galois_mem_lem_318 (ε := ε) hM hε hV)
  rw [Finset.sup_union, e, e, map_mul, map_pow]
  refine le_antisymm (sup_le (mul_le_mul_right (pow_le_pow_left' (le _ (.inl rfl)) _) _)
    (mul_le_mul_right (pow_le_pow_left' (le _ (.inr rfl)) _) _)) (le_sup_iff.2 ((le_max_iff.1 (val_le_lem_304 o.k hM hV)).imp
      (fun h => mul_le_mul_right (pow_le_pow_left' h _) _) fun h => mul_le_mul_right (pow_le_pow_left' h _) _))

theorem artin_galois_exists_of_abs_lem_6 (o : CoreArithmeticNs14) (hB : CoreArithmeticValuesNs L t) (hM : CoreArithmeticNs2878 b.1 M) (hP : P ⊆ S.convexMeasureDef_14) {G : S.CoreArithmeticNs3758 → F} {k : S.CoreArithmeticNs3758 → ℕ}
    (hR : ConvexMeasureNs326 M P G k) (hε : ε = 1 ∨ ε = -1) (h : S.CoreArithmeticNs3758 → F) (a : F) (h1 : ∀ β, h (S.matrix_linear_eq_lem_3368 β) = h β)
    (h2 : ∀ β, M.v β.1 (h β - a) ≤ M.v β.1 (G β)) (h3 : {x : Place Ω F | ¬x.suppSumProdDef 0 (h (M.sp x))}.Finite) :
    ∃ φ, ∀ β V, ArtinGaloisNs1958 M P β V → (φ - h β) / (G β * matrixDef_400 M P β ^ k β) ∈ V := by
  obtain ⟨X⟩ := o.k.zmod_eq_of_lin_indep_lem_2 (Ω := Ω) (F := F)
  obtain ⟨g1, g2⟩ := hR.2.2 ε hε (mvpolyPolyIdealDef_2 M P ε) fun _ => rfl
  have le := fun β => (h2 β).trans (le_of_eq_of_le (by simp [artin_galois_eq_lem_852 hM hP hε]) (ArtinGaloisNs1196.artin_galois_le_lem_3696 g1 β))
  obtain ⟨φ, hφ⟩ := o.abs_exists_lem_148.artin_galois_exists_of_abs_lem_6 L Ω F t hB X b S M hM _ ∅ g1 ⟨fun β _ h => by simp at h, fun i hi => by simp at hi,
    fun i _ => by have := g2 i; omega⟩ h (fun β => by simpa [h1] using abs_mem_lem_8) (fun i Q Q' => by
      rw [← sub_sub_sub_cancel_right _ _ a]
      exact ((M.v i).map_sub _ _).trans (max_le (le ⟨i, Q⟩) (le ⟨i, Q'⟩))) h3
  refine ⟨φ, fun β V hV => ?_⟩
  have := mul_mem (hV.1 _ (hφ β)) (pow_mem (artin_galois_mem_lem_318 hM hε hV) (k β))
  rwa [div_pow, div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ (right_ne_zero_of_mul (g1.ne β))] at this

end CoreArithmeticNs82

theorem abs_eq_lem_252 : IsArtinGaloisEqPred1524 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP G k hR
  refine ⟨(CoreArithmeticNs82.mvpoly_poly_eq_lem_28 o hB hM.pre G k fun ε hε => hR.2.2 ε hε _ fun _ => rfl).imp fun _ h => h.2, fun β₀ =>
    CoreArithmeticNs82.artin_galois_exists_of_abs_lem_6 o hB hM.pre hP.sub hR (.inl rfl) _ 0 (fun β => by simp only [S.prop_fld_1118, or_comm]) (fun β => ?_)
      ((CoreArithmeticNs82.combinatoricsGraphDef_72 o.k (G β₀)).subset fun x hx h => hx ?_)⟩
  · rw [sub_zero]
    split_ifs with h
    · rcases h with rfl | rfl
      · rfl
      · have := (hR.1.matrix_linear_eq_lem_3368 β).2.1
        rwa [map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using hR.1.ne β)] at this
    · simp
  · split_ifs
    exacts [h, .inl rfl]

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314
