import Proofs.NumberField.NumberFieldLinearMapComputableExists
import Proofs.Scheme.SchemeNumberFieldMatrix3
import Proofs.General.AuxLemmas163
import Proofs.Scheme.SchemeIntermediateFieldNumberField3
import Proofs.NumberField.NumberFieldMatrixFinrankEq16
import Proofs.NumberField.NumberFieldMatrixSum
import Proofs.Prime.PrimeMod2

namespace AuxNs4536

open CategoryTheory NumberField Module AuxNs4304 AuxNs2639
open AuxNs2426 (auxDef_7885)

def auxDef_255 : Prop := aux_sym_8238 ∧ ∀ e C, (AuxNs2565.AuxNs2475 e C → AuxNs403 (auxDef_8483 e C) ∧
  AuxNs219 (auxDef_661 e C) ∧ AuxNs20 (auxDef_7885 e C) ∧ auxDef_269 (fun T => finsetDef_173 T e C) Exists ∧
    auxDef_269 (fun T δ => finsetDef_97 T δ e C) ExistsUnique) ∧ (auxDef_269 (fun T => finsetDef_173 T e C) fun _ => True) ∧
    (Computable e → Computable₂ C →
      Computable (auxDef_8483 e C) ∧ Computable₂ (auxDef_661 e C) ∧ Computable₂ (auxDef_7885 e C))

variable {K : aux_decl_563} {A : AuxNs6036 K} {b m : ℕ}

abbrev AuxNs6036.auxDef_7647 {F : Type} [Field F] (A : AuxNs6036 F) : AuxNs2426.AuxNs6036 F :=
  ⟨A.toGrp, A.proper, A.integral⟩

abbrev aux_decl_125 (A : AuxNs2426.AuxNs6036 K) : AuxNs6036 K := ⟨A.toGrp, A.proper, A.integral⟩

theorem aux_iff_lem_1882 {o : Fin m → _} {Z} : A.AuxNs5943 o Z ↔ A.auxDef_7647.AuxNs5943 o Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

variable [NumberField K]

theorem aux_iff_lem_128 {w} : A.AuxNs6688 w ↔ A.auxDef_7647.AuxNs6688 w :=
  (AuxNs2426.aux_iff_lem_128.trans (aux_lem_32008 K A.auxDef_7647.auxDef_13534 w)).symm

theorem aux_iff_lem_1946 {δ} : A.aux_decl_507 b δ ↔ A.auxDef_7647.aux_decl_507 b δ :=
  and_congr_right' (forall₂_congr fun _ _ => aux_iff_lem_128)

theorem aux_sym_4681 : aux_sym_8238 := by
  obtain ⟨h₁, h₂⟩ := AuxNs2426.aux_sym_4681
  refine ⟨fun K _ => ⟨⟨(h₁ K).1.1, (h₁ K).1.2.2⟩, fun A => ?_⟩, fun F _ A => AuxNs2426.aux_eq_lem_8460 A.auxDef_7647,
    fun g => ⟨(h₂ g).1, ?_, ?_, fun n n₀ => ?_⟩⟩
  · obtain ⟨-, a, b, c⟩ := (h₁ K).2 A.auxDef_7647
    exact ⟨AuxNs2426.aux_eq_lem_6444 A.auxDef_7647, fun _ => aux_iff_lem_128, a.subset fun w => mt aux_iff_lem_128.2, b, fun B => ⟨fun m o Z h =>
      ⟨fun k => (c B.auxDef_7647).1 m o Z (aux_iff_lem_1882.1 h) (aux_iff_lem_1882.1 k), fun ⟨f⟩ =>
        aux_iff_lem_1882.2 (AuxNs2426.aux_lem_17647 (A := B.auxDef_7647) (B := A.auxDef_7647) f.symm (aux_iff_lem_1882.1 h))⟩,
      fun b δ f k => aux_iff_lem_1946.2 ((c B.auxDef_7647).2 b δ f (aux_iff_lem_1946.1 k))⟩⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.1
    exact ⟨K, ‹_›, aux_decl_125 A, h⟩
  · obtain ⟨K, _, A, d, w, h⟩ := (h₂ g).2.2.1
    exact ⟨K, ‹_›, aux_decl_125 A, d, w, mt aux_iff_lem_128.1 h⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.2.2 n n₀
    exact ⟨K, ‹_›, aux_decl_125 A, h⟩

theorem sound (e C) : auxDef_269 (fun T => finsetDef_173 T e C) fun _ => True := fun K _ n β T δ b table δ₀ => by
  have e₁ : (fun v => (β.equivFun.symm v : aux_sym_335)) = auxDef_281 β := funext fun v => by
    rw [auxDef_281, Basis.equivFun_symm_apply]
  have e₂ : auxDef_281 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  have h := aux_lem_13895 e C K n β T table _ b (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at h
  rw [e₁]
  exact ⟨fun x hx => (h x hx).elim fun A k => ⟨aux_decl_125 (AuxNs2426.auxDef_12814 A), aux_iff_lem_1946.2
    (AuxNs2426.aux_iff_lem_1946.2 k.1), aux_iff_lem_1882.2 (AuxNs2426.AuxNs5676.aux_lem_33490 k.2)⟩, fun _ _ => trivial⟩

theorem aux_lem_19243 : auxDef_255 := by
  refine ⟨aux_sym_4681, fun e C => ⟨fun h => ?_, sound e C, (AuxNs2426.aux_lem_19243.2 e C).2⟩⟩
  obtain ⟨h₁, h₂, h₃, -⟩ := (AuxNs2426.aux_lem_19243.2 e C).1 h
  refine ⟨fun K _ A S σ Λ k good => h₁ K A.auxDef_7647 S σ Λ k fun w hw => aux_iff_lem_128.1 (good w hw),
    fun g d F _ _ A => h₂ g d F A.auxDef_7647, fun b n K _ d D => ?_, fun K _ n β T δ b t o => ?_,
    fun K _ n β T δ b t o => ?_⟩
  · obtain ⟨l, hl, k⟩ := h₃ b n K d D
    exact ⟨l.map aux_decl_125, (l.length_map _).trans_le hl, fun A good =>
      (k A.auxDef_7647 (aux_iff_lem_1946.1 good)).elim fun B k => ⟨aux_decl_125 B, List.mem_map_of_mem k.1, k.2⟩⟩
  · obtain ⟨_, mem, -, q⟩ := AuxNs2426.aux_lem_6675 h K n β T δ b t o
    obtain rfl := Part.mem_some_iff.1 mem
    exact ⟨(sound e C K n β T δ b t o).1,
      fun A good => ((q A.auxDef_7647).1 (aux_iff_lem_1946.1 good)).imp fun _ => And.imp_right aux_iff_lem_1882.2⟩
  · obtain ⟨p, q⟩ := AuxNs2426.aux_lem_10515 aux_lem_7508 h K n β T δ b t o
    exact ⟨fun x hx => (p x hx).1.elim fun A k => ⟨aux_decl_125 A, aux_iff_lem_1946.2 ((p x hx).2 A k).1, aux_iff_lem_1882.2 k⟩,
      fun A good => (existsUnique_congr fun _ => and_congr_right' aux_iff_lem_1882).2 (q A.auxDef_7647 (aux_iff_lem_1946.1 good))⟩

end AuxNs4536
