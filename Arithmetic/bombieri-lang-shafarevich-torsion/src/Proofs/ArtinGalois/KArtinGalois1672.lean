import Proofs.CoreArithmetic.KCoreArithmeticStruct478
import Proofs.MatrixLinear.MatrixLinearNs1886Fin
import Proofs.PolynomialRings.PolynomialRingsNs64Mem

noncomputable section

open Set IntermediateField UniformBounds MatrixLinearNs2160.MatrixLinearNs718.J
open DynamicalSetting (ArtinGaloisStruct462)

namespace ProjectiveVarieties.K

namespace ArtinGaloisNs2392

theorem artin_galois_prop_lem_1672 (o : CoreArithmeticStruct478) {k L σ : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ]
    (B : Subalgebra k L) [IsFractionRing B L] (fg : B.FG) (D : σ → Derivation k L L) (m : ℕ) (g : L)
    (hD : ∀ i, ∀ x ∈ B, D i x ∈ B) (hg : ∀ O, MatrixLinearRingNs4 k O → (∀ x ∈ B, x ∈ O) → ArtinGaloisNs1958 D O m g 1) : IsIntegral B g := by
  refine ProjectiveVarieties.MatrixLinearNs1886.artin_galois_prop_lem_1672 B fg (o.val_fld_3980 k L B fg) g fun _ _ _ => o.matrix_linear_mem_of_val_lem (integralClosure B L) L g fun O val_iff_lem_160 h => ?_
  obtain ⟨u, h1, h2⟩ := hg O ⟨val_iff_lem_160, (ProjectiveVarieties.MatrixLinearNs1886.core_arithmetic_eq_lem_236 B 0 (fun _ _ => isIntegral_zero) O h).1⟩ fun x hx =>
    (h x).2 ⟨⟨x, isIntegral_algebraMap (R := B) (x := ⟨x, hx⟩)⟩, 1, by simp, by simp⟩
  have j : IsDerivExistsPred14 D u ∈ O := by
    rw [IsDerivExistsPred14, Matrix.det_apply']
    exact sum_mem fun τ _ => mul_mem (intCast_mem O _) (prod_mem fun i _ =>
      (ProjectiveVarieties.MatrixLinearNs1886.core_arithmetic_eq_lem_236 B (D (τ i)) (o.val_fld_6650 k L B fg _ (hD _)) O h).2 _ (h1 i))
  rw [one_mul] at h2
  exact (O.valuation_le_one_iff g).1 (h2.trans (pow_le_one' ((O.valuation_le_one_iff _).2 j) m))

theorem ideal_prime_eq_zero_lem {k R L T : Type} [Field k] [Field R] [Field L] [CommRing T] [Algebra k L] (B : Subalgebra k L)
    (Φ : T →+* L) (M : T →+* R) (j : Function.Injective Φ) (O : ValuationSubring R)
    (h : ∀ b ∈ B, ∃ w, Φ w = b ∧ M w ∈ O) (x : T) (i : IsIntegral B (Φ x)) : M x ∈ O := by
  let e : T ≃+* Φ.range := RingEquiv.ofBijective Φ.rangeRestrict
    ⟨fun a b h => j (congrArg Subtype.val h), Φ.rangeRestrict_surjective⟩
  let ρ : B →+* T := e.symm.toRingHom.comp ((algebraMap B L).codRestrict Φ.range fun b =>
    (h b b.2).imp fun _ t => t.1)
  have h1 : ∀ b, Φ (ρ b) = b := fun b => congrArg Subtype.val (e.apply_symm_apply _)
  have h2 : Φ.comp ρ = algebraMap B L := RingHom.ext h1
  obtain ⟨p, m, ev⟩ := i
  refine UniformBounds.PolynomialRingsNs1620.PolynomialRingsNs64.int (f := M.comp ρ) (fun b => ?_) ⟨p, m, ?_⟩
  · obtain ⟨w, e1, e2⟩ := h b b.2
    rw [RingHom.comp_apply, j ((h1 b).trans e1.symm)]
    exact e2
  · rw [← h2, ← Polynomial.hom_eval₂, map_eq_zero_iff _ j] at ev
    rw [← Polynomial.hom_eval₂, ev, map_zero]

end ArtinGaloisNs2392

theorem artin_galois_eq_lem_1652 : CoreArithmeticStruct478 → IsMatrixLinearExistsPred180 := by
  intro o Ω R _ _ _ _ _ _ d r q t z D₀ y μ linear_recurrence_eq_lem_96 tb polynomial_rings_iff_lem_218 ge _ _ l r' b ψ
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 Ω).injective
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 R).injective
  have := fg_top_iff.1 linear_recurrence_eq_lem_96
  have := fg_top_iff.1 polynomial_rings_iff_lem_218.fg
  have artinGaloisDef_1580 : ArtinGaloisNs ArtinGaloisStruct462 R := fg_top_iff.2 (Algebra.EssFiniteType.comp ArtinGaloisStruct462 Ω R)
  have bu : IsTranscendenceBasis ArtinGaloisStruct462 (Sum.elim (algebraMap Ω R ∘ t) z) := by
    have := (tb.sumElim_comp polynomial_rings_iff_lem_218.tb).comp_equiv (Equiv.sumComm (Fin d) (Fin r))
    have e : Sum.elim (algebraMap Ω R ∘ t) z = Sum.elim z (algebraMap Ω R ∘ t) ∘ Equiv.sumComm (Fin d) (Fin r) :=
      funext fun x => by cases x <;> rfl
    rw [e]
    exact this
  obtain ⟨D', hD', -⟩ := (o.matrixLinearDef_1116 ArtinGaloisStruct462 R artinGaloisDef_1580 _ _ bu).1
  obtain ⟨A, ⟨S, rfl⟩, fr, hT, δ, hδ⟩ := o.schemes_curves_eq_lem_248 ArtinGaloisStruct462 R (Fin d ⊕ Fin r) (range (algebraMap Ω R ∘ b) ∪ range y) D' artinGaloisDef_1580
    ((finite_range _).union (finite_range _))
  have hA : ∀ i, ∀ a ∈ Algebra.adjoin ArtinGaloisStruct462 (S : Set R), D' i a ∈ Algebra.adjoin ArtinGaloisStruct462 (S : Set R) := fun i a ha => by
    have h := (δ i ⟨a, ha⟩).2
    rw [hδ] at h
    exact h
  refine ⟨S.card, fun i => S.equivFin.symm i, fun m s L _ _ _ _ ι P a D F H O matrix_linear_eventually_lem_124 hb => ?_⟩
  have hS : ∀ x ∈ S, x ∈ O := fun x hx => by simpa using hb (S.equivFin ⟨x, hx⟩)
  obtain ⟨-, -, -, -, p2, -⟩ := o.pow.2 Ω R polynomial_rings_iff_lem_218.fg ge L (Fin (s + 1)) ι P
  let B := Algebra.adjoin ArtinGaloisStruct462 (range fun p : Fin (s + 1) × S => ι p.1 p.2)
  have hB : ∀ i, ∀ x ∈ Algebra.adjoin ArtinGaloisStruct462 (S : Set R), ι i x ∈ B := fun i x hx =>
    (Algebra.adjoin_le (S := B.comap ((ι i).restrictScalars ArtinGaloisStruct462)) fun w hw =>
      Algebra.subset_adjoin ⟨(i, ⟨w, hw⟩), rfl⟩) hx
  have top : adjoin ArtinGaloisStruct462 (range fun p : Fin (s + 1) × S => ι p.1 p.2) = ⊤ := by
    set E := adjoin ArtinGaloisStruct462 (range fun p : Fin (s + 1) × S => ι p.1 p.2)
    have c : ∀ i x, ι i x ∈ E := fun i x => by
      obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := Algebra.adjoin ArtinGaloisStruct462 (S : Set R)) x
      rw [map_div₀]
      exact div_mem (algebra_adjoin_le_adjoin _ _ (hB i _ u.2)) (algebra_adjoin_le_adjoin _ _ (hB i _ v.2))
    exact eq_top_iff.2 fun w _ => (P.1.ge.trans (iSup_le (a := E.toSubfield.toIntermediateField fun w =>
      (ι 0).commutes w ▸ c 0 _) fun i _ m => m.elim fun y w => w ▸ c i y)) (mem_top (x := w))
  have : IsFractionRing B L := IsFractionRing.of_field B L fun w => by
    obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, e⟩ := mem_adjoin_iff_div.1 (top.ge (mem_top (x := w)))
    exact ⟨⟨u, hu⟩, ⟨v, core_arithmetic_eq_lem_15176⟩, e⟩
  have := bu.isAlgebraic_field
  have combinatoricsGraphDef_120 : ∀ i x, (ι i).restrictScalars ArtinGaloisStruct462 (Sum.elim (algebraMap Ω R ∘ t) z x) =
      Z t z ι (Sum.map id (Prod.mk i) x) := fun i x => by
    cases x
    exacts [(ι i).commutes _, rfl]
  have hD : ∀ c, ∀ x ∈ B, D c x ∈ B := fun c x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨⟨i, w⟩, rfl⟩ := hx
      have := log_card_sum_le_lem hD'.dual ((ι i).restrictScalars ArtinGaloisStruct462) (D c) w
      refine (show D c (ι i w) = _ from this) ▸ sum_mem fun x _ =>
        mul_mem ?_ (hB i _ (hA x _ (Algebra.subset_adjoin w.2)))
      rw [combinatoricsGraphDef_120, F.dual]
      split_ifs
      exacts [one_mem _, zero_mem _]
    | algebraMap c => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y IsMatrixLinearLePred76 my hx hy => rw [Derivation.leibniz]; exact add_mem (mul_mem IsMatrixLinearLePred76 hy) (mul_mem my hx)
  have int := ArtinGaloisNs2392.artin_galois_prop_lem_1672 o B (Subalgebra.fg_def.2 ⟨_, finite_range _, rfl⟩) D m _ hD fun O' IsConvexMeasureLePred102 h => H O' IsConvexMeasureLePred102
    (fun i => (ι 0).commutes (b i) ▸ h _ (hB 0 _ (hT (.inl ⟨i, rfl⟩)))) fun i j => h _ (hB i _ (hT (.inr ⟨j, rfl⟩)))
  obtain ⟨T, _, Φ, M, σ, j, s1, s2⟩ := UniformBounds.PolynomialRingsNs1620.PolynomialRingsNs64.sum_iff_lem_44 ι p2
  have := ArtinGaloisNs2392.ideal_prime_eq_zero_lem B Φ M j O (fun x hx => ?_) (∑ J, σ 0 (algebraMap Ω R (a J)) * ∏ i, σ i (ψ (J i))) (by
    simpa only [map_sum, map_mul, map_prod, s1, AlgHom.commutes, Algebra.smul_def] using int)
  · simpa only [map_sum, map_mul, map_prod, s2, Algebra.smul_def] using this
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i, w⟩, rfl⟩ := hx
    exact ⟨σ i w, s1 _ _, by rw [s2]; exact hS _ w.2⟩
  | algebraMap c =>
    exact ⟨σ 0 (algebraMap ArtinGaloisStruct462 R c), (s1 _ _).trans (((ι 0).restrictScalars ArtinGaloisStruct462).commutes c), by rw [s2]; exact matrix_linear_eventually_lem_124 c⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, rfl, hu⟩ := hx
    obtain ⟨v, rfl, core_arithmetic_eq_lem_15176⟩ := hy
    exact ⟨u + v, map_add _ _ _, by rw [map_add]; exact add_mem hu core_arithmetic_eq_lem_15176⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl, hu⟩ := hx
    obtain ⟨v, rfl, core_arithmetic_eq_lem_15176⟩ := hy
    exact ⟨u * v, map_mul _ _ _, by rw [map_mul]; exact mul_mem hu core_arithmetic_eq_lem_15176⟩

end ProjectiveVarieties.K
