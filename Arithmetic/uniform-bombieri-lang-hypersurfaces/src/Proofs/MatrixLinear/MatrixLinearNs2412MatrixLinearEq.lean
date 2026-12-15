import Proofs.MatrixLinear.MatrixLinearNs2412PolynomialRingsNs1660
import Proofs.ArtinGalois.QArtinGaloisEq
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs2412
open IntermediateField ArtinGaloisNs3042 Submodule
section
variable (k : Type) {K σ : Type} [Field k] [Field K] [CharZero k] [CharZero K] [Algebra k K] [Algebra.IsAlgebraic ℚ k] [Fintype σ]
  [DecidableEq σ] {z : σ → K}
theorem matrix_linear_eq_lem_1710 {D : σ → Derivation ℚ K K} (f : MatrixLinearNs718.MatrixLinearNs718 z D) : ∃ D' : σ → Derivation k K K, MatrixLinearNs718.MatrixLinearNs718 z D' ∧ ∀ h, MatrixLinearNs718.matrix_linear_eq_lem_128 D' h = MatrixLinearNs718.matrix_linear_eq_lem_128 D h := by
  choose D' e using fun b => Q.artin_galois_eq_zero_lem_722 k (D b)
  have := f.fin
  have := Q.artin_galois_eq_lem_6102 (k₀ := ℚ) k (Set.range z)
  exact ⟨D', ⟨fun a b => (e _ _).trans (f.dual a b), f.ind.extendScalars k, this, inferInstance⟩,
    fun _ => congrArg Matrix.det (Matrix.ext fun _ _ => e _ _)⟩
theorem matrix_linear_eq_lem_4978 {D : σ → Derivation k K K} (f : MatrixLinearNs718.MatrixLinearNs718 z D) (h : ∀ a : K, IsAlgebraic ℚ a → ∃ c, algebraMap k K c = a) : PolynomialRingsNs1660 k K :=
  have := f.fin
  { fg := Q.artin_galois_eq_lem_7668 k (Set.finite_range z), reg := fun a m => IntermediateField.mem_bot.2 (h a (m.restrictScalars ℚ)) }
end
theorem LinearRecurrenceNs138.ex {Ω K : Type} [Field Ω] [Field K] [CharZero Ω] [CharZero K] [Algebra Ω K] (h : LinearRecurrenceNs138 Ω K) (a : K) (m : IsAlgebraic ℚ a) :
    ∃ c : algebraicClosure ℚ Ω, algebraMap _ K c = a := by
  obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.1 (h a m)
  exact ⟨⟨b, mem_algebraicClosure_iff.2 ((isAlgebraic_algebraMap_iff (algebraMap Ω K).injective).1 m)⟩, rfl⟩
theorem matrix_linear_eq_lem_9550 : MatrixLinearStruct114 := fun H ν a n e Ω Y R _ _ _ _ _ _ _ _ _ S abelianHeightsDef_244 matrixDef_284 h f L _ _ _ m ι l X s c l' b artinGaloisDef_1328 ⟨D₃, linear_recurrence_eq_lem_228⟩ s0 h1 h2 h3 => by
  let k := algebraicClosure ℚ Ω
  have : Algebra.IsAlgebraic ℚ k := algebraicClosure.isAlgebraic ℚ Ω
  obtain ⟨⟨D₁, f1⟩, ⟨D₀, linear_recurrence_eq_lem_96⟩, D, f2, ideal_zmod_eventually_lem, mvpolyPolyDef_950⟩ := h.fr
  obtain ⟨_, f1, -⟩ := matrix_linear_eq_lem_1710 k f1
  obtain ⟨_, linear_recurrence_eq_lem_96, -⟩ := matrix_linear_eq_lem_1710 k linear_recurrence_eq_lem_96
  obtain ⟨_, f2, e2⟩ := matrix_linear_eq_lem_1710 k f2
  obtain ⟨_, linear_recurrence_eq_lem_228, -⟩ := matrix_linear_eq_lem_1710 k linear_recurrence_eq_lem_228
  have := matrix_linear_eq_lem_4978 k f1 fun a m => ⟨⟨a, mem_algebraicClosure_iff.2 m⟩, rfl⟩
  have := matrix_linear_eq_lem_4978 k linear_recurrence_eq_lem_96 abelianHeightsDef_244.ex
  have := matrix_linear_eq_lem_4978 k f2 matrixDef_284.ex
  have := matrix_linear_eq_lem_4978 k linear_recurrence_eq_lem_228 artinGaloisDef_1328.ex
  have t := h.tow.1
  rw [← e2] at ideal_zmod_eventually_lem mvpolyPolyDef_950
  obtain ⟨M, p, q⟩ := H k ν a n e Ω Y R S ⟨⟨t, .of_algebraMap_eq fun _ => rfl, .of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply Ω Y R x.1⟩, h.two, ⟨⟨_, f1⟩, ⟨_, linear_recurrence_eq_lem_96⟩, _, f2, ideal_zmod_eventually_lem, mvpolyPolyDef_950⟩, h.lin.trans (span_le_restrictScalars ℚ k _),
    h.top, h.bas, h.int, h.matrix_linear_eq_of_mvpoly_poly_lem_274⟩ f L m ι l X s c l' b ⟨_, linear_recurrence_eq_lem_228⟩ s0 h1 h2 fun O o => h3 O fun c =>
      (IsScalarTower.algebraMap_apply ℚ k R c).symm ▸ o _
  refine ⟨M, p, fun g m O u i D f d => ?_⟩
  obtain ⟨D', f, e⟩ := matrix_linear_eq_lem_1710 k f
  have o := Q.artin_galois_mem_lem_306 k d.1
  rw [← e]
  exact q g m O u i D' f ⟨o, d.2.1, Q.artin_galois_eq_of_mvpoly_poly_lem_18 k (fun c => (O.valuation_le_one_iff _).2 (o c)) d.2.2⟩
end MatrixLinearNs2160.MatrixLinearNs2412
