import Proofs.Scheme.SchemeIntermediateFieldFinrankIff
import Proofs.IntermediateField.IntermediateFieldAlgHomSubalgebraNonempty

noncomputable section
namespace aux_sym_5167.AuxNs99
open IntermediateField AuxNs2369 aux_sym_6463.V

namespace AuxNs2691

theorem aux_eq_lem_8598 {E₀ N₀ E N k M : Type} [Field E₀] [PerfectField E₀] [Field N₀] [Field E] [Field N] [Field k]
    [Field M] [Algebra E₀ N₀] [Algebra E N] [Algebra k M] [Algebra E₀ E] [Algebra E k] [Algebra E₀ k]
    [IsScalarTower E₀ E k] [ha : Algebra.IsAlgebraic E₀ E] (hN : auxDef_3164 E₀ N₀) {i : N₀ →+* N} {i' : N₀ →+* M}
    (h : ∀ a, i (algebraMap E₀ _ a) = algebraMap E _ (algebraMap E₀ E a)) (ht : adjoin E (Set.range i) = ⊤)
    (h' : ∀ a, i' (algebraMap E₀ _ a) = algebraMap k _ (algebraMap E₀ k a)) :
    ∃ θ : N →+* M, (∀ f, θ (i f) = i' f) ∧ ∀ a, θ (algebraMap E N a) = algebraMap k M (algebraMap E k a) := by
  let _ : Algebra N₀ N := i.toAlgebra
  let _ : Algebra E₀ N := ((algebraMap E N).comp (algebraMap E₀ E)).toAlgebra
  let _ : Algebra E₀ M := ((algebraMap k M).comp (algebraMap E₀ k)).toAlgebra
  have : IsScalarTower E₀ E N := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E₀ N₀ N := .of_algebraMap_eq fun a => (h a).symm
  have : IsScalarTower E₀ k M := .of_algebraMap_eq fun _ => rfl
  have := (aux_lem_2201.aux_sym_8123 E₀ N₀ E N hN ha ht).1
  let f : N₀ →ₐ[E₀] M := { i' with commutes' := h' }
  let g : E →ₐ[E₀] M := (IsScalarTower.toAlgHom E₀ k M).comp (IsScalarTower.toAlgHom E₀ E k)
  exact ⟨(Algebra.pushoutDesc N f g fun _ _ => mul_comm _ _).toRingHom, Algebra.pushoutDesc_left N f g _,
    Algebra.pushoutDesc_right N f g _⟩

theorem split (h : AuxNs99.AuxNs101) {F E₀ : Type} (k : Type) [Field F] [Field E₀] [NumberField E₀] [Field k]
    [IsAlgClosed k] [CharZero k] [Algebra F E₀] [Algebra E₀ k] [Algebra.IsAlgebraic E₀ k] {P : Pair F} {m : ℕ}
    (τ : P.AuxStruct11 E₀ m) : ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : aux_sym_6047 k M) (y : Fin m → aux_sym_360 k M),
    aux_sym_6463.V.aux_sym_2928 k M = τ.C.aux_sym_2928 ∧ Function.Injective y ∧ ∀ σ : AuxNs86 m,
      σ.AuxNs346 k (Set.range fun j => (y j).1.valuationSubring) → ∃ (E : Type) (_ : Field E) (_ : NumberField E)
        (_ : Algebra F E) (τ : P.AuxStruct11 E m),
          σ.AuxNs346 E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = aux_sym_5398 (τ.y j).aux_decl_415} := by
  obtain ⟨C', p', i', e', hp', hg', hi', ht', aux_sym_7719, h_step_27837⟩ := aux_lem_1217 (E' := k) τ.C
  obtain ⟨hF, -, hG, -⟩ := aux_sym_4681 k C'
  have fn : aux_sym_6047 k C'.field := ⟨hF.1⟩
  obtain ⟨y, hy, hy'⟩ := aux_lem_24376 C'
  refine ⟨C'.field, inferInstance, inferInstance, fn, fun j => y (e' (τ.y j)), (aux_sym_9579 h hG).trans hg', ?_,
    fun σ ⟨Φ⟩ => ?_⟩
  · let _ : Algebra F k := ((algebraMap E₀ k).comp (algebraMap F E₀)).toAlgebra
    have : IsScalarTower F E₀ k := .of_algebraMap_eq fun _ => rfl
    exact hy.comp (schemeDef_224 τ e' hp' aux_sym_7719).injective
  obtain ⟨s, hs, hΦ⟩ := aux_lem_16053 Φ ht'
  have := hs.to_subtype
  have fin : FiniteDimensional E₀ (adjoin E₀ s) :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have h_step_2048 : s ⊆ adjoin E₀ s := subset_adjoin _ _
  generalize adjoin E₀ s = E at fin h_step_2048
  have aux_sym_1319 : NumberField E := .of_module_finite E₀ E
  let aux_sym_624 : Algebra F E := ((algebraMap E₀ E).comp (algebraMap F E₀)).toAlgebra
  have : IsScalarTower F E₀ E := .of_algebraMap_eq fun _ => rfl
  obtain ⟨C, p, i, e, hp, -, hi, ht, he, hO⟩ := aux_lem_1217 (E' := E) τ.C
  obtain ⟨θ, h1, h2⟩ := aux_eq_lem_8598 (aux_sym_4681 E₀ τ.C).1 hi ht hi'
  refine ⟨E, inferInstance, aux_sym_1319, aux_sym_624, schemeDef_224 τ e hp he, ?_⟩
  let _ : Algebra C.field C'.field := θ.toAlgebra
  have : IsScalarTower E C.field C'.field := .of_algebraMap_eq fun a => (h2 a).symm
  have r : Set.range i' ⊆ Set.range θ := by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, h1 f⟩
  obtain ⟨a, b, c⟩ := hΦ E.toSubfield θ.fieldRange h_step_2048 r fun a ha => ⟨_, h2 ⟨a, ha⟩⟩
  refine nonempty_of_alg_hom_subring_lem (N := C.field) (aux_sym_4681 E C).1 (top_unique (ht'.ge.trans (adjoin.mono _ _ _ r))) Φ
    (fun x => ⟨⟨_, a x⟩, rfl⟩) b c fun O O' o o' d => exists_congr fun j => ?_
  refine .trans ?_ (hO (τ.y j) O o).symm
  refine .trans ?_ ((h_step_27837 (τ.y j) O' o').trans (forall_congr' fun f => by rw [← d, ← h1]; exact Iff.rfl))
  rw [← hy']
  exact ⟨fun z => z ▸ rfl, fun z => (ValuationSubring.toSubring_injective z).symm⟩

end AuxNs2691

theorem aux_lem_12339 (h : AuxStruct163) : AuxNs2800 := by
  rintro F _ _ P _ rfl
  obtain ⟨E₀, _, _, _, -, -, ⟨τ⟩⟩ := (aux_decl_780 F P F).2
  have : Module.Finite F E₀ := .of_restrictScalars_finite ℚ F E₀
  let _ : Algebra E₀ (AlgebraicClosure ℚ) := (IsAlgClosed.lift : E₀ →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom.toAlgebra
  have : Algebra.IsAlgebraic E₀ (AlgebraicClosure ℚ) := .tower_top (K := ℚ) E₀
  rw [← ((aux_sym_9413 F E₀ P.C).2 τ.C τ.p τ.change).1]
  exact AuxNs2691.split h.closure _ τ

end aux_sym_5167.AuxNs99
