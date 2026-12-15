import Proofs.SchemesCurves.MatrixLinearNs1040SchemesCurvesStruct252
import Proofs.SchemesCurves.HyperbolicMvpolyPoly332
import Proofs.SchemesCurves.SchemesCurvesNs574FinrankPrimeEq

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def logDef_18 {n : ℕ} (z : Fin n → K) (a : Fin n → ℕ) (m : Fin n) : K := if 0 < a m then z m else 1

def schemesCurvesDef_386 {n : ℕ} (ζ : Fin n → K) (D : Fin n → Derivation k K K) (coreArithmeticDef_2134 : K) :
    Fin (n + 1) → SchemesCurvesStruct252 k K :=
  Fin.cons (0, 1) fun m => (ζ m • D m, -(ζ m * D m coreArithmeticDef_2134 / coreArithmeticDef_2134))

variable [CharZero k] {n s d : ℕ} {Y₀ Y : ArtinGaloisNs80 k K} {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}
  {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)} {z : Fin n → K}
  {a : Fin n → ℕ} {l : Fin s}

theorem sum_mem_lem_784 (hK : HasTrdeg k K n) (hloc : IsMvpolyPolyPropPred60 Y₀ Y g d b₀ b q z a l) :
    ∃ D : Fin n → Derivation k K K, (∀ m i, D m (z i) = if i = m then 1 else 0) ∧
      (∀ m, ∀ w ∈ Y.localRing b q, D m w ∈ Y.localRing b q) ∧
      ∀ (E : Derivation k K K) (w : K), E w = ∑ m, E (z m) * D m w := by
  classical
  obtain ⟨-, hdiff, -⟩ := hloc
  set V := Submodule.span K (Set.range fun i => KaehlerDifferential.D k K (z i))
  have h_step_hyp_260 : ∀ w ∈ Y.artin_galois_eq_lem_7100 b, KaehlerDifferential.D k K w ∈ V := fun w hw => by
    obtain ⟨c, -, hc⟩ := hdiff w (schemes_curves_mem_of_prime_lem_6 Y b q hw)
    rw [hc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have := SchemesCurvesNs574.schemes_curves_prop_lem_236 Y b
  have htop : ⊤ ≤ V := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := Y.artin_galois_eq_lem_7100 b) w
    rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv]
    exact V.add_mem (V.smul_mem _ (V.smul_mem _ (h_step_hyp_260 _ y.2))) (V.smul_mem _ (h_step_hyp_260 _ x.2))
  obtain ⟨ξ, hξ⟩ := hK
  obtain ⟨B, -⟩ := schemes_curves_eq_lem_2838 hξ
  have : Module.Finite K (Ω[K⁄k]) := Module.Finite.of_basis B
  have hcard : Fintype.card (Fin n) = Module.finrank K (Ω[K⁄k]) := by
    rw [Module.finrank_eq_card_basis B]
  set combinatoricsGraphDef_40 := basisOfTopLeSpanOfCardEqFinrank _ htop hcard
  have hbz : ∀ i, combinatoricsGraphDef_40 i = KaehlerDifferential.D k K (z i) := fun i => by
    simp [combinatoricsGraphDef_40, coe_basisOfTopLeSpanOfCardEqFinrank]
  have happ : ∀ m w, (combinatoricsGraphDef_40.coord m).compDer (KaehlerDifferential.D k K) w =
      combinatoricsGraphDef_40.repr (KaehlerDifferential.D k K w) m := fun _ _ => rfl
  refine ⟨fun m => (combinatoricsGraphDef_40.coord m).compDer (KaehlerDifferential.D k K), fun m i => ?_,
    fun m w hw => ?_, fun E w => ?_⟩
  · rw [happ, ← hbz, Module.Basis.repr_self, Finsupp.single_apply]
  · obtain ⟨c, hc, hD⟩ := hdiff w hw
    rw [happ, hD]
    simp_rw [← hbz]
    rw [combinatoricsGraphDef_40.repr_sum_self]
    exact hc m
  · calc E w = E.liftKaehlerDifferential (KaehlerDifferential.D k K w) :=
          (E.liftKaehlerDifferential_comp_D w).symm
      _ = E.liftKaehlerDifferential (∑ m, combinatoricsGraphDef_40.repr (KaehlerDifferential.D k K w) m • combinatoricsGraphDef_40 m) := by
          rw [combinatoricsGraphDef_40.sum_repr]
      _ = _ := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_smul, hbz, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, mul_comm, happ]

private theorem sum_eq_lem_2212 {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (f : Fin n → Derivation k K K) (w : K) : (∑ m, f m) w = ∑ m, f m w := by
  change Derivation.coeFnAddMonoidHom (∑ m, f m) w = _
  rw [map_sum, Finset.sum_apply]
  rfl

omit [CharZero k] in
theorem schemes_curves_eq_of_sum_lem_4 {ζ : Fin n → K} {D : Fin n → Derivation k K K} {coreArithmeticDef_2134 : K}
    (hζ : ∀ m, ζ m ≠ 0) (hD : ∀ m i, D m (z i) = if i = m then 1 else 0)
    (hsum : ∀ (E : Derivation k K K) (w : K), E w = ∑ m, E (z m) * D m w) :
    ∃ v : Module.Basis (Fin (n + 1)) K (SchemesCurvesStruct252 k K), ⇑v = schemesCurvesDef_386 ζ D coreArithmeticDef_2134 ∧
      ∀ (E : Derivation k K K) (c : K), v.repr (E, c) 0 = c + E coreArithmeticDef_2134 / coreArithmeticDef_2134 ∧
        ∀ m : Fin n, v.repr (E, c) m.succ = E (z m) / ζ m := by
  classical
  set F : (Fin (n + 1) → K) → Derivation k K K := fun f => ∑ m, (f m.succ * ζ m) • D m with hF
  have h_step_hyp_10432 : ∀ f i, F f (z i) = f i.succ * ζ i := fun f i => by
    simp only [hF, sum_eq_lem_2212, Derivation.smul_apply, hD, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hFE : ∀ E : Derivation k K K,
      F (Fin.cons (0 : K) fun m => E (z m) / ζ m) = E := fun E => by
    ext w
    rw [hsum E w, hF, sum_eq_lem_2212]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul, Fin.cons_succ, div_mul_cancel₀ _ (hζ m)]
  let e : SchemesCurvesStruct252 k K ≃ₗ[K] (Fin (n + 1) → K) :=
    { toFun := fun p => Fin.cons (p.2 + p.1 coreArithmeticDef_2134 / coreArithmeticDef_2134) fun m => p.1 (z m) / ζ m
      invFun := fun f => (F f, f 0 - F f coreArithmeticDef_2134 / coreArithmeticDef_2134)
      map_add' := fun p p' => by
        ext i
        refine Fin.cases ?_ (fun m => ?_) i
        · simp only [Fin.cons_zero, Prod.fst_add, Prod.snd_add, Derivation.add_apply, Pi.add_apply]
          ring
        · simp only [Fin.cons_succ, Prod.fst_add, Derivation.add_apply, Pi.add_apply]
          ring
      map_smul' := fun r p => by
        ext i
        refine Fin.cases ?_ (fun m => ?_) i
        · simp only [Fin.cons_zero, Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply,
            smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
          ring
        · simp only [Fin.cons_succ, Prod.smul_fst, Derivation.smul_apply, smul_eq_mul,
            RingHom.id_apply, Pi.smul_apply]
          ring
      left_inv := fun p => by
        have h1 : F (Fin.cons (p.2 + p.1 coreArithmeticDef_2134 / coreArithmeticDef_2134) fun m => p.1 (z m) / ζ m) = p.1 := by
          conv_rhs => rw [← hFE p.1]
          simp only [hF, Fin.cons_succ]
        ext1
        · exact h1
        · simp only [h1, Fin.cons_zero]
          ring
      right_inv := fun f => by
        ext i
        refine Fin.cases ?_ (fun m => ?_) i
        · simp only [Fin.cons_zero]
          ring
        · simp only [Fin.cons_succ, h_step_hyp_10432, mul_div_cancel_right₀ _ (hζ m)] }
  have he : ∀ p, e p = Fin.cons (p.2 + p.1 coreArithmeticDef_2134 / coreArithmeticDef_2134) fun m => p.1 (z m) / ζ m := fun _ => rfl
  refine ⟨Module.Basis.ofEquivFun e, ?_, fun E c => ?_⟩
  · rw [Module.Basis.coe_ofEquivFun]
    funext i
    rw [LinearEquiv.symm_apply_eq, he]
    funext j
    refine Fin.cases ?_ (fun m => ?_) i <;> refine Fin.cases ?_ (fun m' => ?_) j
    · simp [schemesCurvesDef_386]
    · simp [schemesCurvesDef_386]
    · simp only [schemesCurvesDef_386, Fin.cons_succ, Fin.cons_zero, Derivation.smul_apply, smul_eq_mul]
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero m).symm]
      ring
    · simp only [schemesCurvesDef_386, Fin.cons_succ, Derivation.smul_apply, smul_eq_mul, hD,
        Pi.single_apply, Fin.succ_inj]
      split_ifs with h
      · subst h; rw [mul_one, div_self (hζ _)]
      · rw [mul_zero, zero_div]
  · exact ⟨rfl, fun _ => rfl⟩

end Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040
