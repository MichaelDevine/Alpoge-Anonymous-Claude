module
public import Proofs.Submodule.SubmodulePrimeFilter2
import Proofs.General.SumEq
import Proofs.Submodule.SubmoduleLinearMapZmod3

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p m : ℕ} (ι : ℕ ↪ ℕ)

abbrev aux_sym_4243 (a : aux_sym_7019 p m) : aux_sym_1797 → ZMod (p ^ (m + 1)) := aux_sym_198 _ ι a
def zmodDef_144 (N : aux_sym_10453 p m) : aux_sym_1797 → N → ZMod (p ^ (m + 1)) := fun ω a => aux_sym_4243 ι a.1 ω

private def auxDef_5564 (ω : aux_sym_1797) : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := aux_sym_4243 ι a ω
  map_add' a b := congrFun (aux_lem_32335 ι a b) ω
  map_smul' c a := congrFun (aux_eq_lem_4425 ι c a) ω

private def aux_decl_791 {d : ℕ} (x : Fin d → ZMod (p ^ (m + 1))) : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
  ∑ l : Fin d, x l • Finsupp.lapply (l : ℕ)

private def aux_sym_6320 (N : aux_sym_10453 p m) (d : ℕ) : (Fin d → ZMod (p ^ (m + 1))) →+ N → ZMod (p ^ (m + 1)) :=
  .mk' (fun x a => aux_decl_791 x a.1) fun x y => funext fun a => by simp [aux_decl_791, add_mul, Finset.sum_add_distrib]

variable {ι} [Fact p.Prime] {N N' : aux_sym_10453 p m} {g : aux_sym_2902 p m} {d : ℕ} {j : Fin d → ℕ}

private theorem aux_sym_2305 : 2 ≤ p ^ (m + 1) := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)

private theorem aux_iff_lem_147 {ω ω' : aux_sym_1797} : zmodDef_144 ι N ω = zmodDef_144 ι N ω' ↔ N ≤ (auxDef_5564 ι ω).eqLocus (auxDef_5564 ι ω') :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩, fun h => funext fun a => h a.2⟩

private theorem eq_of_linear_map_zmod_lem (ψ : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1))) {a : aux_sym_7019 p m} (ha : a ∈ low p m d) :
    aux_decl_791 (fun l : Fin d => ψ (aux_sym_253 l)) a = ψ a := by
  rw [low, Finsupp.supported_eq_span_single] at ha
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨l, rfl⟩ : ∃ l' : Fin d, (l' : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
  simp [aux_decl_791, Finsupp.single_apply, Fin.val_inj]

private theorem iff_of_zmod_lem_18 {x : Fin d → ZMod (p ^ (m + 1))} : x ∈ (aux_sym_6320 N d).ker ↔ ∀ a ∈ N, aux_decl_791 x a = 0 :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩, fun h => funext fun a => h a a.2⟩

private theorem aux_eq_lem_6745 (h : N ≤ low p m d) :
    zmodDef_144 ι N = aux_sym_6320 N d ∘ fun ω (l : Fin d) => aux_sym_271 (p ^ (m + 1)) (ι l) ω := by
  funext ω a
  simp only [← finsupp_eq_lem_8]
  exact (eq_of_linear_map_zmod_lem (auxDef_5564 ι ω) (h a.2)).symm

private theorem aux_eq_lem_7203 (h : N ≤ low p m d) (h' : N' ≤ low p m d) :
    (aux_sym_6320 (N ⊓ N') d).ker = (aux_sym_6320 N d).ker ⊔ (aux_sym_6320 N' d).ker := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨ψ, h_step_23781, h_step_55671⟩ := AuxNs142.aux_sym_3218 (aux_decl_791 x) (iff_of_zmod_lem_18.1 hx)
    refine AddSubgroup.mem_sup.2 ⟨x - fun l : Fin d => ψ (aux_sym_253 l), ?_, fun l => ψ (aux_sym_253 l), ?_, sub_add_cancel _ _⟩
    · exact (aux_sym_6320 N d).sub_mem_ker_iff.2 (funext fun a => ((eq_of_linear_map_zmod_lem ψ (h a.2)).trans (h_step_23781 a a.2)).symm)
    · exact iff_of_zmod_lem_18.2 fun a ha => (eq_of_linear_map_zmod_lem ψ (h' ha)).trans (h_step_55671 a ha)
  · exact iff_of_zmod_lem_18.2 fun a ha => iff_of_zmod_lem_18.1 hx a ha.1
  · exact iff_of_zmod_lem_18.2 fun a ha => iff_of_zmod_lem_18.1 hx a ha.2

private theorem zmod_iff_lem_21 {i : ℕ} (hi : i ≤ m + 1) (x y : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x = (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * y ↔
      aux_sym_27 p i x = aux_sym_27 p i y := by
  have split : p ^ (m + 1) = p ^ (m + 1 - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  have cast : ∀ z : ZMod (p ^ (m + 1)),
      (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * z = (p ^ (m + 1 - i) * z.val : ℕ) := fun z => by simp
  rw [cast, cast, aux_sym_27, aux_sym_27, ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
  nth_rw 1 [split]
  exact Nat.ModEq.mul_left_cancel_iff' (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

private theorem aux_iff_lem_1705 (hj : ∀ l, j l ≤ m + 1) {ω ω' : aux_sym_1797} : zmodDef_144 ι (aux_decl_431 g j) ω = zmodDef_144 ι (aux_decl_431 g j) ω' ↔
    ∀ l, aux_sym_27 p (j l) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l) ω) = aux_sym_27 p (j l) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l) ω') := by
  rw [aux_iff_lem_147, aux_decl_431, iSup_le_iff]
  refine forall_congr' fun l => ?_
  rw [aux_decl_292, Submodule.span_singleton_le_iff_mem, LinearMap.mem_eqLocus, LinearMap.map_smul, LinearMap.map_smul]
  exact zmod_iff_lem_21 (hj l) _ _

theorem aux_lem_18355 (g : aux_sym_2902 p m) (d : ℕ) : AuxNs2909 fun ω (l : Fin d) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l) ω := by
  convert (aux_lem_25377 (aux_sym_2305 (p := p) (m := m)) (Fin.valEmbedding.trans ι)).aux_decl_574 (aux_sym_7793 _ ι g) using 1
  funext ω l
  rw [aux_sym_4243, aux_sym_1256.aux_sym_53, ← eq_of_zmod_lem_98 ι aux_sym_2305, finsupp_eq_lem_8]
  rfl
theorem aux_lem_10788 {a : aux_sym_7019 p m} (h : auxDef_11798 a) : AuxNs2909 (aux_sym_4243 ι a) := by
  obtain ⟨g, rfl⟩ := h
  exact (aux_iff_lem_1763.1 (aux_lem_18355 g 1)).1 0
theorem aux_lem_22939 (h : N ≤ low p m d) : DependsOn (zmodDef_144 ι N) (finsetDef_233 (p ^ (m + 1)) ι d : Set aux_sym_247) :=
  fun _ _ agree => funext fun a => of_zmod_finset_lem_26 ι (fun _ hl => Finset.mem_range.2 (h a.2 hl)) agree
theorem aux_lem_10252 (h : N ≤ N') : auxDef_10189 (zmodDef_144 ι N) (zmodDef_144 ι N') :=
  fun _ _ e => aux_iff_lem_147.2 (h.trans (aux_iff_lem_147.1 e))
theorem aux_lem_13255 (hj : ∀ l, j l ≤ m + 1) :
    auxDef_10189 (zmodDef_144 ι (aux_decl_431 g j)) (fun ω (l : Fin d) => aux_sym_27 p (j l) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l) ω)) ∧
    auxDef_10189 (fun ω (l : Fin d) => aux_sym_27 p (j l) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l) ω)) (zmodDef_144 ι (aux_decl_431 g j)) :=
  ⟨fun _ _ e => (aux_iff_lem_1705 hj).2 (congrFun e), fun _ _ e => funext ((aux_iff_lem_1705 hj).1 e)⟩
theorem aux_eq_lem_8563 (g : aux_sym_2902 p m) (a : aux_sym_7019 p m) : aux_decl_574 (aux_sym_7793 _ ι g) (aux_sym_4243 ι a) = aux_sym_4243 ι (g.1 a) := eq_of_zmod_lem_98 ι aux_sym_2305 g a
theorem aux_lem_24382 (h : N.FG) (h' : N'.FG) : AuxNs6388 (zmodDef_144 ι N) (zmodDef_144 ι N') (zmodDef_144 ι (N ⊓ N')) := by
  obtain ⟨d, hd⟩ := aux_iff_lem_159.1 (h.sup h')
  obtain ⟨h_step_25962, h_step_41664⟩ := sup_le_iff.1 hd
  rw [aux_eq_lem_6745 h_step_25962, aux_eq_lem_6745 h_step_41664, aux_eq_lem_6745 (inf_le_left.trans h_step_25962)]
  exact AuxNs142.aux_lem_10030 (aux_lem_25377 aux_sym_2305 (Fin.valEmbedding.trans ι)) _ _ _ (aux_eq_lem_7203 h_step_25962 h_step_41664)

end aux_sym_4249.AuxNs4096
