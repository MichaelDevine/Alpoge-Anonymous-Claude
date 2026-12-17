import Proofs.Scheme.MeasureSchemeNumberFieldDefs
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq2
import Proofs.Scheme.SchemeIntermediateFieldNumberField36

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory AuxNs2369
open Scheme (aux_sym_8954)
open scoped ENNReal NNReal TensorProduct

namespace AuxNs1481
variable {E : Type} [Field E] [NumberField E] (C : AuxNs2369 E) {d : Derivation E C.field C.field} {t : C.field}

theorem aux_lem_472 (k : AuxStruct41) (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field => s • aux_decl_196 E m (D E _ t) :=
  have := (k.aux_sym_4098 E C.field (k.aux_sym_4681 E C).1.1).1 t ht
  (k.powers E C.field (k.aux_sym_4681 E C).1.1 t m ⟨ht, inferInstance⟩).1

theorem aux_sym_4681 (k : AuxStruct41) (ht : Transcendental E t) (d1 : d t = 1) (m : ℕ) (φ : C.field) :
    (φ • aux_decl_196 E m (D E _ t) ∈ C.submoduleIInfDef_2 ∅ m ↔ aux_sym_8954 d m φ) ∧ ∀ (v : AbsoluteValue E ℝ) (O : ValuationSubring E),
      (∀ a, a ∈ O ↔ v a ≤ 1) → (IsLogarithmic2 (φ • aux_decl_196 E m (D E _ t)) v ↔ AuxNs376 d O m φ) := by
  obtain ⟨d', -, h2, h3, -, h4⟩ := Scheme.AuxNs2892 k.toAuxStruct70 E C t ht
  obtain rfl : d = d' := Derivation.ext fun a => by
    rw [← Derivation.liftKaehlerDifferential_comp_D, h2 a, LinearMap.map_smul,
      Derivation.liftKaehlerDifferential_comp_D, d1, smul_eq_mul, mul_one]
  refine ⟨h3 m φ, fun v O hO => ⟨fun h W hW => h4 m φ v h W fun a => (hW a).trans (hO a), fun h W hW => ?_⟩⟩
  obtain ⟨c, hc, u, rfl⟩ := h W fun a => (hW a).trans (hO a).symm
  exact ⟨c, hc, u, by rw [h2 u, smul_smul, Scheme.AuxNs2892.aux_eq_lem_3543, smul_smul, div_eq_inv_mul]⟩

theorem aux_iff_lem_1084 (k : AuxStruct41) (ht : Transcendental E t) (d1 : d t = 1) (m : ℕ) {n : ℕ} (s : Fin n → C.field) :
    Submodule.span E (.range fun j => s j • aux_decl_196 E m (D E _ t)) = C.submoduleIInfDef_2 ∅ m ↔
      ∀ φ, aux_sym_8954 d m φ ↔ φ ∈ Submodule.span E (.range s) := by
  have hb := aux_lem_472 C k ht m
  have h : ∀ φ, φ • aux_decl_196 E m (D E _ t) ∈ Submodule.span E (.range fun j => s j • aux_decl_196 E m (D E _ t)) ↔
      φ ∈ Submodule.span E (.range s) := fun φ => by
    simp only [Submodule.mem_span_range_iff_exists_fun, ← smul_assoc, ← Finset.sum_smul]
    exact exists_congr fun a => hb.1.eq_iff
  rw [SetLike.ext_iff, hb.2.forall]
  exact forall_congr' fun φ => by rw [h, (aux_sym_4681 C k ht d1 m φ).1]; exact iff_comm

end AuxNs1481
open AuxNs1481

theorem AuxNs1481 : auxDef_9546 := by
  intro k hb E _ _ C d t m h ht d1 _ hm
  refine ⟨fun hV n s γ γ' h1 h2 h3 h4 => hV n t s γ γ' ht h1.1 ((aux_iff_lem_1084 C k ht d1 m s).2 h1.2)
    (fun v => ⟨(h2 v).1, fun i σ hσ => (k.fld_464 ..).trans_le ((h2 v).2 i σ hσ)⟩)
    (fun v => ⟨(h3 v).1, fun i => ((aux_sym_4681 C k ht d1 m _).2 v.1 _ ((hb E).1 v)).2 ((h3 v).2 i)⟩) h4,
    fun hV n t' s γ γ' ht' h0 h1 h2 h3 h4 => ?_⟩
  obtain ⟨c, c0, hc⟩ := Scheme.aux_lem_18820 k.toAuxStruct70 E C m t' t hm ht' ht
  have hs : ∀ a : Fin n → E, ∑ j, a j • (s j * c) = (∑ j, a j • s j) * c := fun a => by
    simp only [Finset.sum_mul, smul_mul_assoc]
  refine hV n (fun j => s j * c) γ γ' ⟨h0.map' (LinearMap.mulRight E c)
    (LinearMap.ker_eq_bot.2 (mul_left_injective₀ c0)), (aux_iff_lem_1084 C k ht d1 m _).1 ?_⟩
    (fun v => ⟨(h2 v).1, fun i σ hσ => ?_⟩) (fun v => ⟨(h3 v).1, fun i => ?_⟩) h4
  · simpa only [← (hc _).1] using h1
  · rw [hs, ← (hc _).2]
    exact (h2 v).2 i σ hσ
  · rw [hs, ← (aux_sym_4681 C k ht d1 m _).2 v.1 _ ((hb E).1 v), ← (hc _).1]
    exact (h3 v).2 i

end aux_sym_5167.AuxNs6225.aux_sym_956
