import Proofs.IntermediateField.IntermediateFieldMvpolyPoly120
import Proofs.IntermediateField.IntermediateFieldValuationDerivationLe
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEqZero9
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleLe5
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank28
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs2453.S
open MvPolynomial IntermediateField Set Module GT
variable {k L : Type} [Field k] [Field L] [Algebra k L]
theorem hyp {n : ℕ} {w : Option (Fin n) → L} (tb : IsTranscendenceBasis k (w ∘ some)) :
    ∃ R : MvPolynomial (Fin (n + 1)) k, aeval (w ∘ finSuccEquiv n) R = 0 ∧ ∀ P, aeval (w ∘ finSuccEquiv n) P = 0 → R ∣ P := by
  have aux_sym_8790 : (fun o : Option (Fin n) => o.elim (w none) (w ∘ some)) = w := funext (by rintro (_ | _) <;> rfl)
  have aux_sym_2268 : ¬ AlgebraicIndependent k w := fun i => (tb.1.option_iff_transcendental (w none)).1 (aux_sym_8790.symm ▸ i) (tb.isAlgebraic.1 _)
  obtain ⟨R, z, p⟩ := (RingHom.ker_isPrime (aeval (R := k) w)).exists_mem_prime_of_ne_bot (mt algebraicIndependent_iff_ker_eq_bot.2 aux_sym_2268)
  have a := AuxNs2186.AuxNs1759.S.aux_sym_297 (a := w none) tb.1 p (aux_sym_8790.symm ▸ z)
  rw [aux_sym_8790] at a
  refine ⟨rename (finSuccEquiv n).symm R, ?_, fun P u => ?_⟩
  · rw [aeval_rename, Function.comp_assoc, Equiv.self_comp_symm]; exact z
  · have := map_dvd (rename (finSuccEquiv n).symm) (a.1 (rename (finSuccEquiv n) P) (by rwa [aeval_rename]))
    rwa [rename_rename, Equiv.symm_comp_self, rename_id_apply] at this
theorem aux_decl_305 {n : ℕ} (D : Fin n → Derivation k L L) (j : ℕ) (g : L) : AuxNs315 D j g ↔ g ∈ aux_sym_9017.aux_sym_4644 D j := by
  refine ⟨fun h => aux_sym_9017.aux_iff_lem_279.2 fun O o => ?_, fun h O o o' => ?_⟩
  · obtain ⟨a, u, e⟩ := h O o.1 o.2
    refine ⟨fun i => u i, fun i => (u i).2, ?_⟩
    rw [one_mul, ← map_pow]
    exact (O.valuation_le_iff _ _).2 ⟨a, e.symm⟩
  · obtain ⟨u, hu, l⟩ := aux_sym_9017.aux_iff_lem_279.1 h O ⟨o, o'⟩
    rw [one_mul, ← map_pow] at l
    obtain ⟨a, e⟩ := (O.valuation_le_iff _ _).1 l
    exact ⟨a, fun i => ⟨u i, hu i⟩, e.symm⟩
theorem aux_sym_1530 (aux_sym_8551 : aux_sym_9017.auxDef_13503) : AuxNs2186.S.aux_sym_9859 := by
  intro va aux_sym_2926 k L _ _ _ _ _ n v z D gt tb aux_sym_3558 ev
  have aux_sym_4243 : aux_sym_9017.AuxStruct153 z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun aux_sym_3558 a) b).trans Matrix.one_apply⟩
  have sp : ∀ j, Submodule.span k {g | AuxNs315 D j g} = aux_sym_9017.aux_sym_4644 D j := fun j => by
    rw [show {g | AuxNs315 D j g} = (aux_sym_9017.aux_sym_4644 D j : Set L) from Set.ext (aux_decl_305 D j), Submodule.span_eq]
  have lv := aux_sym_8551 k L gt.1 (Fin n) z D aux_sym_4243
  have : SetLike.GradedMonoid (aux_sym_9017.aux_sym_4644 D) :=
    { one_mem := (aux_decl_305 D 0 1).1 fun O _ _ => ⟨1, fun _ => 1, by rw [pow_zero, mul_one]; rfl⟩
      mul_mem := fun i j _ _ a b => (lv i).2.1 j (Submodule.mul_mem_mul a b) }
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ 2 ^ (n + 12) := ⟨_, rfl⟩
  obtain ⟨g, aux_sym_6713, a, w, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := AuxNs2186.AuxNs5892.S.aux_sym_138 gt.1 tb (va n k L z D gt.1 aux_sym_9017.AuxNs5783.aux_sym_3431 tb aux_sym_3558 gt m hm.ge)
    fun _ O _ _ => ⟨1, fun _ => 1, by rw [Matrix.det_isEmpty, one_pow, mul_one]; rfl⟩
  simp only [sp] at aux_sym_9490
  obtain ⟨R, z, h⟩ := hyp aux_sym_3055
  have d := aux_sym_373 hm (aux_sym_377 (hm ▸ Nat.two_pow_pos _) _ h (aux_sym_9017.aux_sym_4644 D) (fun j => (lv j).1) (ev.mono fun j u => by rwa [sp] at u) aux_sym_6713 ((aux_decl_305 D m g).1 a) fun i => aux_sym_9490 _)
  have f := aux_sym_2926 k L (n + 1) R.totalDegree _ (w ∘ finSuccEquiv n) ⟨{R}, fun A e => (congrArg _ e).le, rfl⟩ (gen z h)
    (by rwa [(finSuccEquiv n).surjective.range_comp])
  have l := (Nat.cast_le (α := ℕ∞)).2 (Nat.pow_le_pow_right two_pos d)
  exact ⟨f.1.trans l, fun W _ _ q => (f.2 W q).trans l⟩
end AuxNs2186.AuxNs2453.S
