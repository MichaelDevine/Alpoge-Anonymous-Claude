import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs860

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F]

theorem artin_galois_iff_lem_772 {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (β : S.CoreArithmeticNs3758) : M.CoreArithmeticNs16 (S.matrix_linear_eq_lem_3368 β) = M.CoreArithmeticNs16 β := by
  ext a
  simp only [ComplexAnalyticNs64.CoreArithmeticNs16, ComplexAnalyticNs64.Over, Set.mem_ofPred_eq, S.prop_fld_1118]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem artin_galois_ne_zero_lem_92 {S : MatrixLinearNs2202 L} (β : S.CoreArithmeticNs3758) : S.matrix_linear_eq_lem_3368 β ∈ S.convexMeasureDef_14 ↔ β ∈ S.convexMeasureDef_14 := by
  simp only [MatrixLinearNs2202.convexMeasureDef_14, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.prop_fld_1118]
  exact ne_comm

theorem artin_galois_iff_lem_218 {S : MatrixLinearNs2202 L} (P : Finset S.CoreArithmeticNs3758) (β : S.CoreArithmeticNs3758) :
    (S.matrix_linear_eq_lem_3368 β ∈ P ∨ S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β) ∈ P) ↔ (β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P) := by
  rw [S.prop_fld_1118, or_comm]

theorem submodule_eq_lem_50 {W : Type} [AddCommGroup W] [Module F W] (V : ValuationSubring F) {g h q : W} {k r : F}
    (hk : k ∈ V) (hk' : k⁻¹ ∈ V) (core_arithmetic_exists_lem_758 : k ≠ 0) (hr : r ∈ V) (e : h = k • (r • g + q)) :
    Submodule.span V ({g, h} : Set W) = Submodule.span V {q, g} := by
  have hq : q = k⁻¹ • h - r • g := by
    rw [e, smul_smul, inv_mul_cancel₀ core_arithmetic_exists_lem_758, one_smul, add_sub_cancel_left]
  apply le_antisymm
  · refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨Submodule.subset_span (by simp),
      Set.singleton_subset_iff.2 ?_⟩)
    rw [e]
    exact matrix_linear_mem_lem_2108 hk (add_mem (matrix_linear_mem_lem_2108 hr (Submodule.subset_span (by simp)))
      (Submodule.subset_span (by simp)))
  · refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨?_,
      Set.singleton_subset_iff.2 (Submodule.subset_span (by simp))⟩)
    rw [hq]
    exact sub_mem (matrix_linear_mem_lem_2108 hk' (Submodule.subset_span (by simp)))
      (matrix_linear_mem_lem_2108 hr (Submodule.subset_span (by simp)))

theorem submodule_eq_lem_170 {ρ : ℕ} {b : Valuation Ω ℝ≥0} {d : Finset (MatrixLinearBaseNs Ω F ρ)} (V : ValuationSubring F)
    (hV : MatrixLinearNs622 b V) (hc : ∀ i ∈ d, i.c = 1)
    (core_arithmetic_eq_lem_4516 : (sum_eq_lem_1098 d : Set (Fin ρ → Ω)) = insert 0 (Set.range fun j => Pi.single j 1)) (coeff_ne_zero_of_val_lem : d.Nonempty) (u : F) :
    Submodule.span V ((fun e => u • up F e) '' core_arithmetic_mem_lem_4 b d) =
      Submodule.span V ((u • ·) '' Set.range fun j : Fin ρ => ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
  have h_prod_hyp_2 : ∀ j, (Pi.single j (1 : Ω) : Fin ρ → Ω) ∈ core_arithmetic_mem_lem_4 b d := fun j i hi => by
    rw [hc i hi, one_smul]
    exact Submodule.subset_span (by rw [core_arithmetic_eq_lem_4516]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have hint : ∀ v ∈ core_arithmetic_mem_lem_4 b d, ∀ j, b (v j) ≤ 1 := by
    intro v core_arithmetic_eq_lem_15176 j
    obtain ⟨i, hi⟩ := coeff_ne_zero_of_val_lem
    have hv' := core_arithmetic_eq_lem_15176 i hi
    rw [hc i hi, one_smul] at hv'
    clear core_arithmetic_eq_lem_15176
    induction hv' using Submodule.span_induction with
    | mem x hx =>
      rw [core_arithmetic_eq_lem_4516] at hx
      rcases hx with rfl | ⟨k, rfl⟩
      · simp
      · by_cases h : j = k
        · subst h; simp
        · simp [h]
    | zero => simp
    | add x y _ _ hx hy => exact (b.map_add _ _).trans (max_le hx hy)
    | smul a x _ hx =>
      change b (a * x j) ≤ 1
      rw [map_mul]
      exact mul_le_one' ((Valuation.mem_integer_iff _ _).1 a.2) hx
  have mvpoly_poly_ideal_exists_lem_42 : ∀ e : Fin ρ → Ω, up F e = ∑ j, algebraMap Ω F (e j) • ((Pi.single j 1 : Fin ρ → F), (0 : F)) := by
    intro e
    refine Prod.ext (funext fun k => ?_) ?_ <;>
      simp [up, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, Algebra.smul_def]
  have h_step_hyp_48564 : ∀ j, up F (Pi.single j (1 : Ω)) = ((Pi.single j 1 : Fin ρ → F), (0 : F)) := by
    intro j
    refine Prod.ext (funext fun k => ?_) ?_
    · by_cases h : k = j
      · subst h; simp [up]
      · simp [up, h]
    · simp [up]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    simp only
    rw [mvpoly_poly_ideal_exists_lem_42 e, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_comm]
    exact matrix_linear_mem_lem_2108 (hV _ (hint e he j)) (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨_, h_prod_hyp_2 j, by simp only [h_step_hyp_48564]⟩

theorem artin_galois_eq_lem_6498 {S : MatrixLinearNs2202 L} {ρ : ℕ} (X : Frame Ω F) (M : ComplexAnalyticNs64 Ω F S) (P : Finset S.CoreArithmeticNs3758)
    (lam : S.CoreArithmeticNs3758 → Fin ρ → F) (io : S.CoreArithmeticNs3758 → Fin ρ) (β : S.CoreArithmeticNs3758) (u : F)
    (h_step_hyp_46212 : ∀ j, lam (S.matrix_linear_eq_lem_3368 β) j = lam β j +
      if (β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P) ∧ j = io β then M.gen X β / (M.par β * M.par (S.matrix_linear_eq_lem_3368 β)) else 0)
    (hx : matrixDef_400 M P β ≠ 0) (hy : matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) ≠ 0) (hg : M.gen X β ≠ 0) (hg' : M.gen X (S.matrix_linear_eq_lem_3368 β) ≠ 0) :
    u • matrixLinearDef_1624 X M P lam (S.matrix_linear_eq_lem_3368 β) = (M.gen X β / M.gen X (S.matrix_linear_eq_lem_3368 β)) •
      ((matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) / matrixDef_400 M P β) • (u • matrixLinearDef_1624 X M P lam β) +
        (u / matrixDef_400 M P β) • up F (if β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P then Pi.single (io β) (1 : Ω) else 0)) := by
  by_cases hc : β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P
  · have e1 : matrixDef_400 M P β = M.par β := ite_eq_left_of_eq_true _ _ (eq_true hc)
    have e2 : matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) = M.par (S.matrix_linear_eq_lem_3368 β) := ite_eq_left_of_eq_true _ _ (eq_true ((artin_galois_iff_lem_218 P β).2 hc))
    rw [e1] at hx ⊢
    rw [e2] at hy ⊢
    refine Prod.ext (funext fun j => ?_) ?_
    · by_cases hj : j = io β
      · subst hj
        simp [matrixLinearDef_1624, up, h_step_hyp_46212, hc, e1, e2]
        field_simp
      · simp [matrixLinearDef_1624, up, h_step_hyp_46212, hc, hj, e1, e2]
        field_simp
    · simp [matrixLinearDef_1624, up, e1, e2]
      field_simp
  · have e1 : matrixDef_400 M P β = 1 := ite_eq_right_of_eq_false _ _ (eq_false hc)
    have e2 : matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) = 1 := ite_eq_right_of_eq_false _ _ (eq_false (mt (artin_galois_iff_lem_218 P β).1 hc))
    rw [e1, e2]
    refine Prod.ext (funext fun j => ?_) ?_
    · simp [matrixLinearDef_1624, up, h_step_hyp_46212, hc, e1, e2]
      field_simp
    · simp [matrixLinearDef_1624, up, e1, e2]
      field_simp

theorem matrix_linear_eq_lem_226 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a x g l : Γ) (hg : g ≠ 0) :
    (a * (x / g)) ^ 3 * (l * g ^ 3) = (x * a) ^ 3 * l := by
  rw [mul_pow, div_pow, mul_pow]
  calc a ^ 3 * (x ^ 3 / g ^ 3) * (l * g ^ 3) = a ^ 3 * (x ^ 3 / g ^ 3 * g ^ 3) * l := by ac_rfl
    _ = (x ^ 3 * a ^ 3) * l := by rw [div_mul_cancel₀ _ (pow_ne_zero 3 hg), mul_comm (a ^ 3)]

end ArtinGaloisNs860

theorem artin_galois_eq_lem_3694 : IsMatrixLinearEqPred268 := by
  intro k abs_exists_lem_148 hC L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd V hV
  have absDef_164 := hP.model
  obtain ⟨i₀, hi₀, -⟩ := hd.base
  have key : ∀ β, (∀ a ∈ M.CoreArithmeticNs16 β, a ∈ V) → matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) / matrixDef_400 M P β ∈ V → ConvexMeasureNs1206 t E b.1 d V := by
    intro β hO hr
    have h_eq_hyp_4800 : ∀ a ∈ M.CoreArithmeticNs16 (S.matrix_linear_eq_lem_3368 β), a ∈ V := by
      rw [ArtinGaloisNs860.artin_galois_iff_lem_772]
      exact hO
    have hcan := hC L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hO
    have h_eq_hyp_486 := hC L Ω F t hB hg E.X E.l E.k hE.can b S M P hP (S.matrix_linear_eq_lem_3368 β) V h_eq_hyp_4800
    have h_step_hyp_57022 : max 1 (V.valuation (algebraMap Ω F t)) ^ E.k ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have hl : E.l.sup V.valuation ≠ 0 := fun h => h_step_hyp_57022 (by rw [← hcan, h, zero_mul])
    have abs_sum_le_lem_246 : V.valuation (M.gen E.X β) ≠ 0 := fun h => h_step_hyp_57022 (by rw [← hcan, h]; simp)
    have h_ne_zero_hyp_1958 : V.valuation (M.gen E.X (S.matrix_linear_eq_lem_3368 β)) ≠ 0 := fun h => h_step_hyp_57022 (by rw [← h_eq_hyp_486, h]; simp)
    have h_val_hyp_16 : V.valuation (M.gen E.X β) = V.valuation (M.gen E.X (S.matrix_linear_eq_lem_3368 β)) :=
      (pow_left_inj₀ zero_le zero_le three_ne_zero).1 (mul_left_cancel₀ hl (hcan.trans h_eq_hyp_486.symm))
    have hg0 : M.gen E.X β ≠ 0 := fun h => abs_sum_le_lem_246 (by rw [h, map_zero])
    have h_ne_zero_hyp_436 : M.gen E.X (S.matrix_linear_eq_lem_3368 β) ≠ 0 := fun h => h_ne_zero_hyp_1958 (by rw [h, map_zero])
    have hk : V.valuation (M.gen E.X β / M.gen E.X (S.matrix_linear_eq_lem_3368 β)) = 1 := by
      rw [map_div₀, h_val_hyp_16, div_self h_ne_zero_hyp_1958]
    have h_mem_hyp_1920 : M.gen E.X β / M.gen E.X (S.matrix_linear_eq_lem_3368 β) ∈ V := (V.valuation_le_one_iff _).1 hk.le
    have h_mem_hyp_2584 : (M.gen E.X β / M.gen E.X (S.matrix_linear_eq_lem_3368 β))⁻¹ ∈ V :=
      (V.valuation_le_one_iff _).1 (by rw [map_inv₀, hk, inv_one])
    have hxy : matrixDef_400 M P β ≠ 0 ∧ matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) ≠ 0 := by
      by_cases hc : β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P
      · have hn : β ∈ S.convexMeasureDef_14 :=
          hc.elim (fun h => hP.sub h) fun h => (ArtinGaloisNs860.artin_galois_ne_zero_lem_92 β).1 (hP.sub h)
        obtain ⟨c₀, hc₀, -, he⟩ := (absDef_164.par β).2.2 hn
        have hpp : M.par β * M.par (S.matrix_linear_eq_lem_3368 β) ≠ 0 := by
          rw [he]
          exact (map_ne_zero _).2 hc₀
        have e1 : matrixDef_400 M P β = M.par β := ite_eq_left_of_eq_true _ _ (eq_true hc)
        have e2 : matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) = M.par (S.matrix_linear_eq_lem_3368 β) :=
          ite_eq_left_of_eq_true _ _ (eq_true ((ArtinGaloisNs860.artin_galois_iff_lem_218 P β).2 hc))
        rw [e1, e2]
        exact ⟨left_ne_zero_of_mul hpp, right_ne_zero_of_mul hpp⟩
      · have e1 : matrixDef_400 M P β = 1 := ite_eq_right_of_eq_false _ _ (eq_false hc)
        have e2 : matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) = 1 :=
          ite_eq_right_of_eq_false _ _ (eq_false (mt (ArtinGaloisNs860.artin_galois_iff_lem_218 P β).1 hc))
        rw [e1, e2]
        exact ⟨one_ne_zero, one_ne_zero⟩
    have hxV : matrixDef_400 M P β ∈ V := by
      unfold matrixDef_400
      split_ifs
      · exact hO _ (absDef_164.par β).1
      · exact V.one_mem
    have hrel := ArtinGaloisNs860.artin_galois_eq_lem_6498 E.X M P lam io β (G β) (hF.jump β) hxy.1 hxy.2 hg0 h_ne_zero_hyp_436
    have hball : ∀ j, (Pi.single j (1 : Ω) : Fin ρ → Ω) ∈ core_arithmetic_mem_lem_4 b.1 d := fun j i hi => by
      rw [hd.submodule_eq_lem_354.1 i hi, one_smul]
      exact Submodule.subset_span (by rw [hd.submodule_eq_lem_354.2]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    refine ⟨G β, matrixDef_400 M P β, (G β • matrixLinearDef_1624 E.X M P lam β).2, hG.complex_analytic_eq_lem_98.ne β, hxy.1, ?_, (hd.size β V hO).symm,
      hxV, ⟨if β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P then Pi.single (io β) 1 else 0, ?_, ?_, (G β • matrixLinearDef_1624 E.X M P lam β).1, ?_⟩, ?_⟩
    · simp only [matrixLinearDef_1624, Prod.smul_snd, smul_eq_mul, mul_one]
      exact mul_ne_zero (hG.complex_analytic_eq_lem_98.ne β) (div_ne_zero hxy.1 hg0)
    · split_ifs
      · exact hball _
      · intro i _
        rw [smul_zero]
        exact zero_mem _
    · refine ⟨if β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P then 1 else 0, Pi.single (io β) 1,
        by rw [hd.submodule_eq_lem_354.2]; exact Set.mem_insert_of_mem _ ⟨io β, rfl⟩, ?_⟩
      split_ifs <;> simp
    · change polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V = _
      rw [hd.span β V hO, Set.image_union, Submodule.span_union, Submodule.span_union,
        ArtinGaloisNs860.submodule_eq_lem_170 V hV hd.submodule_eq_lem_354.1 hd.submodule_eq_lem_354.2 ⟨i₀, hi₀⟩ (G β), Set.image_insert_eq, Set.image_singleton,
        Prod.mk.eta, ArtinGaloisNs860.submodule_eq_lem_50 V h_mem_hyp_1920 h_mem_hyp_2584 (div_ne_zero hg0 h_ne_zero_hyp_436) hr hrel]
    · simp only [matrixLinearDef_1624, Prod.smul_snd, smul_eq_mul, mul_one]
      rw [absDef_436, ← hcan, map_mul, map_mul, map_div₀]
      exact ArtinGaloisNs860.matrix_linear_eq_lem_226 _ _ _ _ abs_sum_le_lem_246
  obtain ⟨β, hβ⟩ := abs_exists_lem_148.centre L Ω F t hB E.X b S M absDef_164.pre V hV
  rcases V.mem_or_inv_mem (matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) / matrixDef_400 M P β) with h | h
  · exact key β hβ h
  · refine key (S.matrix_linear_eq_lem_3368 β) (by rw [ArtinGaloisNs860.artin_galois_iff_lem_772]; exact hβ) ?_
    rwa [S.prop_fld_1118, ← inv_div]

end Arithmetic2.Parshin.ArtinGaloisNs2
