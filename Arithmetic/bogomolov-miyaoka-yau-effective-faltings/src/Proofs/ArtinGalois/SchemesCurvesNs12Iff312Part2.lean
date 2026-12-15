import Proofs.CoreArithmetic.SchemesCurvesNs12CoreArithmeticStruct526

noncomputable section
namespace Arithmetic2.SmoothCurve.SchemesCurvesNs12
open CategoryTheory AlgebraicGeometry IntermediateField AbelianHeightsStateNs

private theorem val_iff_lem_312 {L L' : Type} [Field L] [Field L'] (ψ : L →+* L') (W : ValuationSubring L') (x : L) :
    (W.comap ψ).valuation x < 1 ↔ W.valuation (ψ x) < 1 := by
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap,
    map_inv₀, map_eq_zero]

private theorem log_eventually_lem_32 (b : CoreArithmeticStruct526) (g : IsSchemesCurvesExistsPred20) (c : IsInjIffPred) : IsSchemesCurvesPropPred72 fun Φ {n K L} _ _ _ _ W p =>
    ∃ (φ : Φ.CoreArithmeticNs1128 K) (e : φ.C.field ≃ₐ[K] L) (x : Fin (n + 1) → φ.C.CoreArithmeticNs62), φ.t = p 0 ≫ Φ.π ∧
      ∀ j, (x j).1 ≫ φ.i = p j ∧ ∀ f, e f ∈ W j ↔ f ∈ localRing (x j).polynomial_rings_prop_lem_22 := fun Φ _ K L _ _ _ _ q W p h => by
  obtain ⟨φ, e, ht, rfl⟩ := g _ K L _ q h.generic
  obtain ⟨-, -, h3, h4⟩ := c _ K φ
  choose x hx using fun j => (h3 (p j)).1 ((h.base j).trans ht.symm)
  refine ⟨φ, e, x, ht, fun j => ⟨hx j, fun f => ?_⟩⟩
  rw [← (h4 (x j) ((W j).comap (e : φ.C.field →+* L))).1 ⟨fun a => ?_, fun f a ha => ?_⟩]
  · rfl
  · simpa using (h.mvpoly_poly_eq_lem_874 j).1 a
  · obtain ⟨_, hw, l⟩ := (h.mvpoly_poly_eq_lem_874 j).2 f a (hx j ▸ ha)
    obtain ⟨w, hw', rfl⟩ := (((b.val_fld_1774 Φ.X _ φ.q).2.2 L _).2 _ _).1 hw
    exact ⟨w, hw', (val_iff_lem_312 _ _ _).2 (by simpa using l)⟩

theorem artin_galois_eq_lem_3346 : IsCoreArithmeticEqPred1186 := fun b g c r Φ n K L _ _ _ _ q W p h m => by
  obtain ⟨φ, e, x, -, hx⟩ := log_eventually_lem_32 b g c Φ n K L q W p h
  have inj : Function.Injective x := fun j l e => h.injective (by rw [← (hx j).1, e, (hx l).1])
  refine (m K φ.C (x 0) (x ∘ Fin.succ) (inj.comp (Fin.succ_injective n)) fun ⟨j, e⟩ => j.succ_ne_zero (inj e)).subset ?_
  rintro _ ⟨q', p', h', rfl⟩
  obtain ⟨φ', e', x', ht, hx'⟩ := log_eventually_lem_32 b g c Φ n K L q' W p' h'
  obtain ⟨f, hf, hp⟩ := r K φ.C φ'.C (e'.trans e.symm)
  have u (j) : (x j).1 ≫ f.hom ≫ φ'.i = p' j := by
    rw [← Category.assoc, hp (x j) (x' j) fun g => by rw [← (hx j).2, ← (hx' j).2]; simp, (hx' j).1]
  refine ⟨f.hom ≫ φ'.i, ?_, u 0, fun j => Set.mem_of_eq_of_mem (congrArg sum_eq_lem_44 (u j.succ)) (h'.mem j)⟩
  simpa [ht] using (IsPullback.of_horiz_isIso ⟨hf.trans (Category.comp_id _).symm⟩).paste_horiz φ'.isPullback

end Arithmetic2.SmoothCurve.SchemesCurvesNs12
