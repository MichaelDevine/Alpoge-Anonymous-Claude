import Proofs.IntermediateField.IntermediateFieldMvpolyTraceDefs
import Proofs.IntermediateField.IntermediateFieldValuationDerivation17
set_option autoImplicit false

namespace AuxNs5267.aux_sym_9203
open IntermediateField aux_sym_10583 Submodule
section
variable (k : Type) {K σ : Type} [Field k] [Field K] [CharZero k] [CharZero K] [Algebra k K] [Algebra.IsAlgebraic ℚ k] [Fintype σ]
  [DecidableEq σ] {z : σ → K}
theorem derivation_eq_lem_8 {D : σ → Derivation ℚ K K} (f : aux_sym_2504.aux_sym_2504 z D) : ∃ D' : σ → Derivation k K K, aux_sym_2504.aux_sym_2504 z D' ∧ ∀ h, aux_sym_2504.aux_sym_211 D' h = aux_sym_2504.aux_sym_211 D h := by
  choose D' e using fun b => Q.derivation_eq_lem_28 k (D b)
  have := f.fin
  have := Q.aux_lem_19604 (k₀ := ℚ) k (Set.range z)
  exact ⟨D', ⟨fun a b => (e _ _).trans (f.dual a b), f.ind.extendScalars k, this, inferInstance⟩,
    fun _ => congrArg Matrix.det (Matrix.ext fun _ _ => e _ _)⟩
theorem of_derivation_alg_hom_lem_7 {D : σ → Derivation k K K} (f : aux_sym_2504.aux_sym_2504 z D) (h : ∀ a : K, IsAlgebraic ℚ a → ∃ c, algebraMap k K c = a) : aux_sym_7723 k K :=
  have := f.fin
  { fg := Q.intermediate_field_lem_54 k (Set.finite_range z), reg := fun a m => IntermediateField.mem_bot.2 (h a (m.restrictScalars ℚ)) }
end
theorem aux_sym_8737.ex {Ω K : Type} [Field Ω] [Field K] [CharZero Ω] [CharZero K] [Algebra Ω K] (h : aux_sym_8737 Ω K) (a : K) (m : IsAlgebraic ℚ a) :
    ∃ c : algebraicClosure ℚ Ω, algebraMap _ K c = a := by
  obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.1 (h a m)
  exact ⟨⟨b, mem_algebraicClosure_iff.2 ((isAlgebraic_algebraMap_iff (algebraMap Ω K).injective).1 m)⟩, rfl⟩
theorem aux_lem_22608 : auxDef_4055 := fun H ν a n e Ω Y R _ _ _ _ _ _ _ _ _ S aux_sym_2906 aux_sym_2847 h f L _ _ _ m ι l X s c l' b aux_sym_9065 ⟨D₃, aux_sym_2616⟩ s0 h1 h2 h3 => by
  let k := algebraicClosure ℚ Ω
  have : Algebra.IsAlgebraic ℚ k := algebraicClosure.isAlgebraic ℚ Ω
  obtain ⟨⟨D₁, f1⟩, ⟨D₀, aux_sym_1305⟩, D, f2, aux_sym_3336, aux_sym_7167⟩ := h.fr
  obtain ⟨_, f1, -⟩ := derivation_eq_lem_8 k f1
  obtain ⟨_, aux_sym_1305, -⟩ := derivation_eq_lem_8 k aux_sym_1305
  obtain ⟨_, f2, e2⟩ := derivation_eq_lem_8 k f2
  obtain ⟨_, aux_sym_2616, -⟩ := derivation_eq_lem_8 k aux_sym_2616
  have := of_derivation_alg_hom_lem_7 k f1 fun a m => ⟨⟨a, mem_algebraicClosure_iff.2 m⟩, rfl⟩
  have := of_derivation_alg_hom_lem_7 k aux_sym_1305 aux_sym_2906.ex
  have := of_derivation_alg_hom_lem_7 k f2 aux_sym_2847.ex
  have := of_derivation_alg_hom_lem_7 k aux_sym_2616 aux_sym_9065.ex
  have t := h.tow.1
  rw [← e2] at aux_sym_3336 aux_sym_7167
  obtain ⟨M, p, q⟩ := H k ν a n e Ω Y R S ⟨⟨t, .of_algebraMap_eq fun _ => rfl, .of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply Ω Y R x.1⟩, h.two, ⟨⟨_, f1⟩, ⟨_, aux_sym_1305⟩, _, f2, aux_sym_3336, aux_sym_7167⟩, h.lin.trans (span_le_restrictScalars ℚ k _),
    h.top, h.bas, h.int, h.aux_sym_5331⟩ f L m ι l X s c l' b ⟨_, aux_sym_2616⟩ s0 h1 h2 fun O o => h3 O fun c =>
      (IsScalarTower.algebraMap_apply ℚ k R c).symm ▸ o _
  refine ⟨M, p, fun g m O u i D f d => ?_⟩
  obtain ⟨D', f, e⟩ := derivation_eq_lem_8 k f
  have o := Q.alg_hom_mem_lem_10 k d.1
  rw [← e]
  exact q g m O u i D' f ⟨o, d.2.1, Q.aeval_eq_of_valuation_mvpoly_lem k (fun c => (O.valuation_le_one_iff _).2 (o c)) d.2.2⟩
end AuxNs5267.aux_sym_9203
