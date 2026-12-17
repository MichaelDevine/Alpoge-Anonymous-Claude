import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldValuationSubmoduleNeZero
set_option autoImplicit false
namespace AuxNs2186.AuxNs6587.C
open Set aux_sym_9017 AuxNs2186.C
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)

theorem aux_sym_10921 (aux_sym_7975 : aux_sym_9017.submoduleDef_7) (fin : aux_sym_9017.auxDef_5734) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (rel : aux_sym_9017.auxDef_3761) : AuxNs2186.C.auxDef_8799 := by
  intro k K _ _ _ _ h_step_32123 σ _ _ z D aux_sym_4243
  classical
  have mem : ∀ μ m g, g ∈ aux_sym_6930 D μ m ↔ aux_sym_1905 D μ m (fun _ => 1) g := fun μ m g => by
    obtain ⟨U, hU⟩ := (aux_sym_7975 k K h_step_32123 σ z D aux_sym_4243 μ m fun _ => 1).1
    exact ⟨fun h => (hU g).1 (Submodule.span_le.2 (fun a p => (hU a).2 p) h), fun h => Submodule.subset_span h⟩
  refine ⟨fun μ m => ⟨mem μ m, fun ⟨T, hT⟩ => ?_, fun p g h O o π u => ?_, fun p n a => ⟨p, aux_sym_138 aux_sym_4243.tb n a⟩⟩, fun ι _ b w aux_sym_6643 => ⟨?_, fun h i => (mem _ _ _).2 fun O o => ?_⟩,
    fun F τ _ _ _ _ _ _ y D' f => ?_⟩
  · obtain ⟨δ, δ0, c, n, ν, h⟩ := fin k K h_step_32123 σ z D aux_sym_4243 _ fun i => (T.equivFin.symm i : K)
    refine aux_lem_433 (((Submodule.fg_span ((finite_range z).insert 1)).pow _).mul (Submodule.fg_span (finite_range ν))) (pow_ne_zero _ δ0) fun g p => h m m g fun O o => ?_
    exact (((aux_sym_7975 k K h_step_32123 σ z D aux_sym_4243 μ m fun _ => 1).2.2 g ((mem _ _ _).1 p)).2.2 _ (fun i => (T.equivFin.symm i : K))
      (fun O o q => hT O o fun t a => by simpa using q (T.equivFin ⟨t, a⟩)) O o).mono (one_mul _).le
  · obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (ex m (p O))
    rw [e, pow_add, ← mul_assoc, mul_comm]
    exact ((mem _ _ _).1 h O o π u).smul (by rw [mul_one, map_pow]; exact pow_le_one' u.2.1.le d)
  · refine ⟨((finite_range z).union (finite_range b)).toFinset, fun O _ h => max_eq_left (Nat.sInf_le ⟨one_pos, fun i π _ => ⟨z, fun j => h _ (by simp), ?_⟩⟩)⟩
    rw [ceilDiv_one, Nat.sub_self, pow_zero, mul_one, aux_sym_7980, show (Matrix.of fun a c => D a (z c)) = 1 from Matrix.ext fun a c => (aux_sym_4243.dual a c).trans Matrix.one_apply.symm,
      Matrix.det_one, map_one, one_pow, mul_one]
    exact (O.valuation_le_one_iff _).2 (h _ (by simp))
  · have q := Nat.sInf_mem (s := {r | 0 < r ∧ ∀ i, AuxNs2186.P.aux_sym_998 D (fun _ => r) O w (b i) 1}) ⟨w, aux_sym_6643, fun i => h i O o⟩
    rw [aux_sym_9404, max_eq_right q.1]
    exact q.2 i
  · obtain ⟨z', e, tb, rfl, h⟩ := ext aux_sym_4243.tb f.tb
    obtain ⟨⟨E, aux_sym_9634, -⟩, r⟩ := aux_sym_7649 k K h_step_32123 σ z' tb
    obtain ⟨aux_sym_9461, aux_sym_5952⟩ := r z D aux_sym_4243
    exact ⟨(aux_sym_7980 D z')⁻¹, inv_ne_zero aux_sym_9461, fun O o m g γ => ((rel k F K σ τ z' E D' e aux_sym_9634 f h).2 O o m _ γ).symm.trans
      (exists_congr fun u => and_congr_right fun _ => by rw [aux_sym_5952 E aux_sym_9634 u]; exact aux_sym_43 O aux_sym_9461 g _ γ m)⟩

end AuxNs2186.AuxNs6587.C
