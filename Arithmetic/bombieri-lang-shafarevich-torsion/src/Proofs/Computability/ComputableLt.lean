import Proofs.MvPolynomial.MvpolyComplexComputableDefs
import Proofs.Complex.ComplexComputable
set_option autoImplicit false

namespace aux_sym_4970.AuxNs892

theorem aux_sym_4440 (P : ℕ → E → Prop) (b : ℕ → ℕ) (h : aux_sym_8606 id P) (hb : Primrec b) : aux_sym_8606 id fun (k : ℕ) t => ∀ n < b k, P (k.pair n) t := by
  obtain ⟨φ, h⟩ := h
  refine ⟨.aux_sym_9758 _ _ (aux_sym_297 hb) Primrec₂.right (.all φ), fun k t => ?_⟩
  simp only [AuxStruct153.aux_sym_305, Nat.unpair_pair, h, id]

theorem aux_lem_13456 : aux_sym_4970.AuxStruct245.auxDef_4867 := fun s => ⟨{
  G := aux_sym_8606 id
  add := ⟨.aux_sym_9758 _ _ .id aux_sym_7321 .add, fun _ _ => eq_comm⟩
  mul := ⟨.aux_sym_9758 _ _ .id aux_sym_7321 .mul, fun _ _ => eq_comm⟩
  nat := fun p h => (aux_sym_4440 (fun _ _ => False) _ ⟨.and .one (.not .one), fun _ _ => (and_not_self_iff _).symm⟩ (aux_sym_78 h).1).imp fun _ o k t => ((aux_sym_78 h).2 k).trans (o k t)
  not := fun _ ⟨φ, h⟩ => ⟨.not φ, fun k t => not_congr (h k t)⟩
  and := fun _ _ ⟨φ, h⟩ ⟨ψ, h'⟩ => ⟨.and φ ψ, fun k t => and_congr (h k t) (h' k t)⟩
  aux_sym_9758 := fun _ g v ⟨φ, h⟩ hg aux_sym_6589 => ⟨.aux_sym_9758 g v hg aux_sym_6589 φ, fun k t => h (g k) (t ∘ v k)⟩
  aux_sym_4440 := aux_sym_4440
  all := fun P b ⟨φ, h⟩ hb => ⟨.not (.ex (.and (.aux_sym_9758 _ _ .id (Primrec₂.const 1) .add) (.not (.aux_sym_9758 _ _ .id (computable_lem_713 hb) φ)))), fun k t =>
    (aux_iff_lem_871 (m := AuxStruct245.aux_sym_4646) (fun _ _ _ => rfl) b k (P k) t).trans (not_congr (exists_congr fun _ => and_congr Iff.rfl (not_congr (h k _))))⟩
  search := fun P ⟨φ, h⟩ => s (fun a => P (Nat.pair a.1 a.2)) ⟨φ, fun _ e => h _ e⟩ }⟩

end aux_sym_4970.AuxNs892
