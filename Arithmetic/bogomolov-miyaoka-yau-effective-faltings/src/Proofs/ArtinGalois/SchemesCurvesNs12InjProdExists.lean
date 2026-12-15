import Proofs.ConvexMeasure.WittSubspaceWeightsNs4NormLeAnalytic
import Proofs.ArtinGalois.CoreArithmeticNs12IrredExists
import Proofs.SchemesCurves.SmoothCurveAmple

noncomputable section
namespace Arithmetic2.SmoothCurve.SchemesCurvesNs12
open Polynomial IntermediateField NumberField Height MilnorWood Module CoreArithmeticNs12

variable (b : AbelianHeightsStateNs.CoreArithmeticStruct36) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
include b

theorem CoreArithmeticNs12.inj_prod_exists_lem {P : Pair F} (σ : P.MatrixLinearNs30 E n) {u : P.C.field} {f : F[X]} (h : P.IsSchemesCurvesIffPred52 u f) :
    ∃ (U : σ.C.field) (α : Fin n → E), f.map (algebraMap F E) = ∏ j, (.X - C (α j)) ∧ Function.Injective α ∧ E⟮U⟯ = ⊤ ∧
      U ∉ localRing σ.x.polynomial_rings_prop_lem_22 ∧ ∀ j, VanishesAt (σ.y j).polynomial_rings_prop_lem_22 (U - algebraMap E _ (α j)) := by
  obtain ⟨e, he, core_arithmetic_eq_lem_15176, hp, inj, ht⟩ := inj_val_iff_lem_2 b σ.C
  obtain ⟨i, hi, top, hr⟩ := b.val_fld_248 F E P.C σ.C σ.p σ.change
  have ev (p : F[X]) : i (aeval u p) = aeval (i u) (p.map (algebraMap F E)) :=
    map_aeval_eq_aeval_map (RingHom.ext fun a => (hi a).symm) p u
  have hg : E⟮i u⟯ = ⊤ := eq_top_iff.2 (top ▸ adjoin_le_iff.2 (by
    rintro _ ⟨g, rfl⟩
    obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff F g).1 (h.1 ▸ mem_top)
    exact (mem_adjoin_simple_iff E _).2 ⟨_, _, by rw [map_div₀, ev, ev]⟩))
  have hx : i u ∉ localRing σ.x.polynomial_rings_prop_lem_22 := fun c => h.2.1 (σ.point ▸ (hr _ _).1.1 c)
  have m := h.2.2.1.map (algebraMap F E)
  have mvpoly_poly_le_of_submodule_lem (j) : (e (σ.y j).polynomial_rings_prop_lem_22).1.valuation (aeval (i u) (f.map (algebraMap F E))) < 1 := ev f ▸ (core_arithmetic_eq_lem_15176 _ _).1
    ((hr _ _).2.2 ((h.2.2.2 f).1 dvd_rfl _ (σ.divisor.ge ⟨j, rfl⟩)))
  have mu (j) := core_arithmetic_mem_lem_830 (e _).2 m (mvpoly_poly_le_of_submodule_lem j)
  choose α hα using fun j => (hp (σ.y j)).2 _ (mu j)
  have hα' (j) : (e (σ.y j).polynomial_rings_prop_lem_22).1.valuation (aeval (i u) (.X - C (α j) : E[X])) < 1 := by simpa using hα j
  have le (j l) (c : α j = α l) := polynomial_rings_le_of_irred_val_lem hg (e _).2 (mu j) (e _).2 (mu l) (irreducible_X_sub_C _) (hα' j) (c ▸ hα' l)
  have h_step_hyp_27438 : Function.Injective α := fun j l c =>
    σ.injective (inj (e.injective (Subtype.ext (le_antisymm (le j l c) (le l j c.symm)))))
  refine ⟨i u, α, eq_of_monic_of_associated m (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _)
    (associated_of_dvd_dvd ?_ (Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C h_step_hyp_27438) fun j =>
      dvd_iff_isRoot.2 (artin_galois_eq_zero_of_mvpoly_poly_lem_94 (e _).2 (hα j) (mvpoly_poly_le_of_submodule_lem j)))), h_step_hyp_27438, hg, hx, fun j => (core_arithmetic_eq_lem_15176 _ _).2 (hα j)⟩
  obtain ⟨N, hN⟩ := abs_exists_of_irred_lem (p := ∏ j, (.X - C (α j))) m.ne_zero fun r hr' ⟨s, hs⟩ => by
    obtain ⟨W, hW, coreArithmeticDef_1512, l⟩ := polynomial_rings_eq_lem_5426 (ht _ _ hx) hr'.not_isUnit
    obtain ⟨z, hz⟩ := e.surjective ⟨W, hW⟩
    obtain rfl : (e z).1 = W := congrArg _ hz
    obtain ⟨j, rfl⟩ := σ.divisor.le (artin_galois_mem_lem_776 b h ((hr z _).2.1 ((core_arithmetic_eq_lem_15176 _ _).2 (by
      rw [ev, hs, mul_comm, map_mul]; exact val_lt_lem_230 (artin_galois_mem_of_mvpoly_poly_lem_90 hW coreArithmeticDef_1512 s) l))))
    exact (polynomial_rings_dvd_of_irred_val_lem hW coreArithmeticDef_1512 hr' l (hα' j)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  exact (((b.core_arithmetic_eq_lem_11450 F).1 P).2 u f h).1.map.squarefree.isRadical N _ hN

theorem CoreArithmeticNs12.artin_galois_prop_lem_1242 {C : SmoothCurve E} {x : C.CoreArithmeticNs62} {y : Fin n → C.CoreArithmeticNs62} {U : C.field} {α : Fin n → E}
    {i j : Fin n} {H : ℝ} (hα : α j ≠ α i) (hU : E⟮U⟯ = ⊤) (hx : U ∉ localRing x.polynomial_rings_prop_lem_22)
    (hy : ∀ l, VanishesAt (y l).polynomial_rings_prop_lem_22 (U - algebraMap E _ (α l))) (hH : diffHeight α ≤ H) :
    IsMvpolyPolyFinrankExistsPred60 (insert x (Set.range y)) 1 H := by
  obtain ⟨e, he, core_arithmetic_eq_lem_15176, -, -, ht⟩ := inj_val_iff_lem_2 b C
  have h0 := (_root_.map_ne_zero (algebraMap E C.field)).2 (sub_ne_zero.2 hα)
  obtain ⟨z, rfl⟩ : ∃ z, U = algebraMap E _ (α j - α i) * z + algebraMap E _ (α i) :=
    ⟨(U - algebraMap E _ (α i)) / algebraMap E _ (α j - α i), by field_simp; ring⟩
  have hz : z ∉ (e x.polynomial_rings_prop_lem_22).1 := fun c => hx ((he _ _).1 (add_mem (mul_mem ((e _).2 _) c) ((e _).2 _)))
  refine ⟨E, C.field, _, inferInstance, _, inferInstance, inferInstance, .id _, ![z, 0], .X 1, fun _ => rfl, by simp,
    ⟨artin_galois_eq_lem_5068 hU (add_mem (mul_mem (_root_.algebraMap_mem _ _) (subset_adjoin _ _ ⟨0, rfl⟩))
      (_root_.algebraMap_mem _ _)), MvPolynomial.X_ne_zero _, by simp, (MvPolynomial.totalDegree_X _).le⟩,
    ht _ _ (mt (he _ _).2 hz), ?_, ?_⟩
  · simpa [logHeightSuppCoeffDef, MvPolynomial.support_X] using (logHeight_nonneg _).trans hH
  · rintro _ (rfl | ⟨l, rfl⟩)
    · exact ⟨_, he _, .inl hz⟩
    refine ⟨_, he _, .inr ⟨(α l - α i) / (α j - α i), ?_, ?_⟩⟩
    · convert val_lt_lem_230 ((e _).2 (α j - α i)⁻¹) ((core_arithmetic_eq_lem_15176 _ _).1 (hy l)) using 2
      rw [map_div₀, map_inv₀, map_sub _ (α l)]; field_simp; simp; ring
    · rw [finrank_self, Nat.cast_one, one_mul, logHeight₁_div_eq_logHeight]
      convert (logHeight_comp_le ![(l, i), (j, i)] _).trans hH using 2
      exact List.ofFn_injective rfl

omit b in
theorem artin_galois_ne_lem_8 : AbelianHeightsStateNs.CoreArithmeticStruct36 → IsSchemesCurvesExistsPred158 := fun b n hn => by
  have ne : (⟨1, hn⟩ : Fin n) ≠ ⟨0, two_pos.trans_le hn⟩ := by simp
  refine ⟨fun d ε B h F E _ _ _ _ _ P σ S hd g good m hm => ?_, fun h d => ?_⟩
  · obtain ⟨u, f, hf⟩ := ((b.core_arithmetic_eq_lem_11450 F).1 P).1.1 g
    obtain ⟨U, α, e, inj, hU, hx, hy⟩ := inj_prod_exists_lem b σ hf
    have := (div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1 (h F E P u f α S hd hf e good)
    intro t s a s' a' h1 h2 h3 h4
    rw [σ.divisor] at h2 h3
    refine (artin_galois_prop_lem_2400 b WittSubspaceWeightsNs4.convex_measure_eq_lem_1908 (inj.ne ne) hm hU hx hy t s a s' a' h1 h2 h3 h4).trans ?_
    rw [mul_assoc]
    gcongr
    refine this.trans ?_
    unfold bound
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨B, h⟩ := h d
    refine ⟨1, max 2 B, fun F E _ _ _ _ _ P σ S hd g good => ?_⟩
    obtain ⟨u, f, hf⟩ := ((b.core_arithmetic_eq_lem_11450 F).1 P).1.1 g
    obtain ⟨U, α, e, inj, hU, hx, hy⟩ := inj_prod_exists_lem b σ hf
    refine artin_galois_prop_lem_1242 b (inj.ne ne) hU hx hy
      (((div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1 (h F E P u f α S hd hf e good)).trans ?_)
    unfold bound
    rw [Real.log_abs]
    gcongr <;> simp

end Arithmetic2.SmoothCurve.SchemesCurvesNs12
