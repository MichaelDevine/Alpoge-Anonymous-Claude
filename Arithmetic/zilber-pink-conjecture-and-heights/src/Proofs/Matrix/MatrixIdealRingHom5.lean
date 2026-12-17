import Proofs.Derivation.DerivationMatrixDetDefs2
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Derivation.DerivationMatrixIdeal3
import Proofs.Matrix.MatrixDetIdealLe6
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6522
open Matrix Filter aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424
open aux_sym_7836 (AuxNs4060)
variable {n l m m' m'' p : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ Λ' : aux_sym_5566.AuxStruct24 l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : AuxStruct76 n m R} {b : AuxStruct76 n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : aux_sym_5046 n A} {u : Fin m → A}
namespace AuxNs4585
variable (o : AuxNs4585 p H Λ a)
include o
variable (hp : p.Prime) (h : aux_sym_6279 p I π)
include hp h
variable (aux_sym_5355 : AuxNs462 (.span {π}) x x')
include aux_sym_5355
variable (t : aux_sym_6522 H a I x x' Y)
include t
end AuxNs4585
theorem aux_lem_25129 : idealDef_53 := fun _ _ H s => (aux_lem_2426 s).aux_lem_508 fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h aux_sym_5355 => by
  have o := aux_sym_3139 ok
  refine ⟨o.aux_exists_lem_380 hp h aux_sym_5355, fun Y t => ?_⟩
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := o.aux_lem_20795 hp h aux_sym_5355 t
  have := h.2.2.1
  exact ⟨aux_sym_8407, fun i j => Ideal.mem_span_singleton.2 (aux_sym_6691 i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).aux_sym_10918 h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) aux_sym_8407 (low (e ▸ aux_sym_6691)), fun _ _ => o.aux_lem_31803 hp h aux_sym_5355 t⟩⟩
theorem aux_lem_19089 : idealRingHomDef_2 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ h_step_33489 fl _ _ _ _ _ _ h aux_sym_5355 t =>
  (aux_sym_3139 ok).eq_of_ring_hom_lem_372 hp h aux_sym_5355 t (aux_sym_3139 h_step_33489) fl⟩
theorem aux_lem_3331 : derivationIdealRingHomDef := fun _ _ H s => (aux_lem_2426 s).aux_lem_508 fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa aux_sym_4565 => by
  have o := aux_sym_3139 ok
  have h := of_prime_lem_49 hp (by have := (g.2 p μ hp l w).1; omega) pa
  have aux_sym_5355 := fun x : R →+* A => of_ring_hom_lem_98 (x := x) aux_sym_4565 ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.aux_exists_lem_380 hp h (aux_sym_5355 x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := o.aux_lem_20795 hp h (aux_sym_5355 x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).aux_sym_10918 h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) aux_sym_8407 (low aux_sym_6691)
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := ok.wn
  refine ⟨⟨_, aux_lem_31527 c1 (of_ring_hom_lem_48 aux_sym_5336 x), by rw [aux_sym_5555, Matrix.map_mul, eq_of_ring_hom_lem_222, ← mul_assoc, c2, mul_assoc]⟩, fun d => aux_lem_4758
    (o.aux_lem_31348 h.2.2.2.1 (aux_lem_8855 ok) d) (o.aux_lem_20093 hp h (aux_sym_5355 x) t (d.map_natCast p) (ideal_mem_lem_28 d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have aux_sym_1112 : AuxNs462 _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.aux_exists_lem_380 hp h aux_sym_1112
  have z' := of_ideal_ring_hom_lem_14 φ (aux_le_lem φ) z
  have t₃ := o.aux_lem_31803 hp h aux_sym_1112 t₂ (aux_sym_5355 x') t₁
  rw [AuxNs4985, mul_assoc, ← o.eq_of_ring_hom_lem_372 hp h z.1 z o (aux_lem_8855 ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.aux_exists_lem_380 hp h t₃.1).unique t₃ (o.aux_lem_31803 hp h (aux_sym_5355 x) t z'.1 z')]⟩
theorem aux_lem_1726 : idealDef_23 := fun _ _ H s => (aux_lem_2426 s).aux_lem_508 fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.aux_sym_1211.elim fun e he => (aux_sym_3139 ok).aux_lem_18544 hp h G e he x, fun _ => G.exists_of_ideal_lem h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩
end aux_sym_6671.aux_sym_6522
