module
public import Proofs.Submodule.SubmodulePrimeFilterLe
import Proofs.Finset.FinsetCardEq5
import Proofs.Submodule.SubmoduleLinearMapIdeal5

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

private def aux_decl_791 {d : ℕ} (x : Fin d → ZMod (p ^ (m + 1))) :
    aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
  ∑ l : Fin d, x l • Finsupp.lapply (l : ℕ)

private def aux_sym_6320 (N : aux_sym_10453 p m) (d : ℕ) :
    (Fin d → ZMod (p ^ (m + 1))) →+ N → ZMod (p ^ (m + 1)) :=
  .mk' (fun x a => aux_decl_791 x a.1) fun x y => funext fun a => by
    simp [aux_decl_791, add_mul, Finset.sum_add_distrib]

variable {ι} [Fact p.Prime] {N N' : aux_sym_10453 p m} {g : aux_sym_2902 p m} {d : ℕ} {j : Fin d → ℕ}

private theorem aux_sym_2305 : 2 ≤ p ^ (m + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)

private theorem aux_iff_lem_147 {ω ω' : aux_sym_1797} :
    zmodDef_144 ι N ω = zmodDef_144 ι N ω' ↔ N ≤ (auxDef_5564 ι ω).eqLocus (auxDef_5564 ι ω') :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩,
    fun h => funext fun a => LinearMap.mem_eqLocus.1 (h a.2)⟩

private theorem eq_of_linear_map_zmod_lem (ψ : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1))) {a : aux_sym_7019 p m}
    (ha : a ∈ low p m d) : aux_decl_791 (fun l : Fin d => ψ (aux_sym_253 l)) a = ψ a := by
  rw [low, Finsupp.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [aux_decl_791, LinearMap.sum_apply, Finset.sum_eq_single (⟨i, hi⟩ : Fin d)]
    · simp [aux_sym_253]
    · intro l _ hl
      simp [show i ≠ l from fun e => hl (Fin.ext e.symm)]
    · simp
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

private theorem iff_of_zmod_lem_18 {x : Fin d → ZMod (p ^ (m + 1))} :
    x ∈ (aux_sym_6320 N d).ker ↔ ∀ a ∈ N, aux_decl_791 x a = 0 := by
  simp [AddMonoidHom.mem_ker, aux_sym_6320, funext_iff]

private theorem aux_eq_lem_6745 (h : N ≤ low p m d) :
    zmodDef_144 ι N = aux_sym_6320 N d ∘ fun ω (l : Fin d) => aux_sym_271 (p ^ (m + 1)) (ι l) ω := by
  funext ω a
  refine (eq_of_linear_map_zmod_lem (auxDef_5564 ι ω) (h a.2)).symm.trans ?_
  exact congrArg (fun x => aux_decl_791 x a.1) (funext fun l => congrFun (finsupp_eq_lem_8 ι l) ω)

private theorem aux_eq_lem_7203 (h : N ≤ low p m d) (h' : N' ≤ low p m d) :
    (aux_sym_6320 (N ⊓ N') d).ker = (aux_sym_6320 N d).ker ⊔ (aux_sym_6320 N' d).ker := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => iff_of_zmod_lem_18.2 fun a ha =>
    iff_of_zmod_lem_18.1 hx a ha.1) fun x hx => iff_of_zmod_lem_18.2 fun a ha => iff_of_zmod_lem_18.1 hx a ha.2)
  obtain ⟨ψ, hN, hN'⟩ := AuxNs142.aux_sym_3218 (aux_decl_791 x) (iff_of_zmod_lem_18.1 hx)
  have hy : _ ∈ (aux_sym_6320 N' d).ker :=
    iff_of_zmod_lem_18.2 fun a ha => (eq_of_linear_map_zmod_lem ψ (h' ha)).trans (hN' a ha)
  have hxy : x - (fun l : Fin d => ψ (aux_sym_253 l)) ∈ (aux_sym_6320 N d).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    funext a
    exact (hN a a.2).symm.trans (eq_of_linear_map_zmod_lem ψ (h a.2)).symm
  simpa using AddSubgroup.add_mem_sup hxy hy

private theorem zmod_iff_lem_21 {i : ℕ} (hi : i ≤ m + 1) (x y : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x = (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * y ↔
      aux_sym_27 p i x = aux_sym_27 p i y := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
  rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, aux_sym_27, aux_sym_27, ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_eq_natCast_iff]
  have h := Nat.ModEq.mul_left_cancel_iff' (a := x.val) (b := y.val) (m := p ^ i)
    (pow_ne_zero (m + 1 - i) (Fact.out : p.Prime).ne_zero)
  rwa [← pow_add, Nat.sub_add_cancel hi] at h

private theorem aux_iff_lem_1705 (hj : ∀ l, j l ≤ m + 1) {ω ω' : aux_sym_1797} :
    zmodDef_144 ι (aux_decl_431 g j) ω = zmodDef_144 ι (aux_decl_431 g j) ω' ↔
      ∀ l, aux_sym_27 p (j l) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l) ω) =
        aux_sym_27 p (j l) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l) ω') := by
  rw [aux_iff_lem_147, aux_decl_431, iSup_le_iff]
  refine forall_congr' fun l => ?_
  rw [aux_decl_292, Submodule.span_singleton_le_iff_mem, LinearMap.mem_eqLocus, map_smul, map_smul]
  exact zmod_iff_lem_21 (hj l) _ _

theorem aux_eq_lem_8563 (g : aux_sym_2902 p m) (a : aux_sym_7019 p m) : aux_decl_574 (aux_sym_7793 _ ι g) (aux_sym_4243 ι a) = aux_sym_4243 ι (g.1 a) :=
  eq_of_zmod_lem_98 ι aux_sym_2305 g a

theorem aux_lem_18355 (g : aux_sym_2902 p m) (d : ℕ) :
    AuxNs2909 fun ω (l : Fin d) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l) ω := by
  convert (aux_lem_25377 (q := p ^ (m + 1)) aux_sym_2305 (Fin.valEmbedding.trans ι : Fin d ↪ ℕ)).aux_decl_574
    (aux_sym_7793 _ ι g) using 1
  funext ω l
  rw [aux_sym_4243, aux_sym_1256.aux_sym_53, ← eq_of_zmod_lem_98 ι aux_sym_2305]
  exact congrFun (finsupp_eq_lem_8 ι l) _

theorem aux_lem_10788 {a : aux_sym_7019 p m} (h : auxDef_11798 a) : AuxNs2909 (aux_sym_4243 ι a) := by
  obtain ⟨g, rfl⟩ := h
  exact (aux_iff_lem_1763.1 (aux_lem_18355 g 1)).1 0

theorem aux_lem_22939 (h : N ≤ low p m d) :
    DependsOn (zmodDef_144 ι N) (finsetDef_233 (p ^ (m + 1)) ι d : Set aux_sym_247) := by
  intro ω ω' agree
  rw [aux_eq_lem_6745 h]
  refine congrArg (aux_sym_6320 N d) (funext fun l => ?_)
  simp only [aux_sym_271, agree _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2))]

theorem aux_lem_10252 (h : N ≤ N') : auxDef_10189 (zmodDef_144 ι N) (zmodDef_144 ι N') :=
  fun _ _ e => aux_iff_lem_147.2 (h.trans (aux_iff_lem_147.1 e))

theorem aux_lem_13255 (hj : ∀ l, j l ≤ m + 1) :
    auxDef_10189 (zmodDef_144 ι (aux_decl_431 g j)) (fun ω (l : Fin d) => aux_sym_27 p (j l) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l) ω)) ∧
    auxDef_10189 (fun ω (l : Fin d) => aux_sym_27 p (j l) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l) ω)) (zmodDef_144 ι (aux_decl_431 g j)) :=
  ⟨fun _ _ e => (aux_iff_lem_1705 hj).2 (congrFun e),
    fun _ _ e => funext ((aux_iff_lem_1705 hj).1 e)⟩

private theorem aux_lem_32179 (h : N.FG) : ∃ d, N ≤ low p m d := by
  obtain ⟨s, rfl⟩ := h
  refine ⟨s.sup (·.support.sup id) + 1, Submodule.span_le.2 fun a ha l hl => ?_⟩
  exact Nat.lt_add_one_of_le
    ((Finset.le_sup (f := id) hl).trans (Finset.le_sup (f := (·.support.sup id)) ha))

theorem aux_lem_24382 (h : N.FG) (h' : N'.FG) :
    AuxNs6388 (zmodDef_144 ι N) (zmodDef_144 ι N') (zmodDef_144 ι (N ⊓ N')) := by
  obtain ⟨d, hd⟩ := aux_lem_32179 (h.sup h')
  obtain ⟨hN, hN'⟩ := sup_le_iff.1 hd
  rw [aux_eq_lem_6745 hN, aux_eq_lem_6745 hN', aux_eq_lem_6745 (inf_le_left.trans hN)]
  exact AuxNs142.aux_lem_10030 (aux_lem_25377 aux_sym_2305 (Fin.valEmbedding.trans ι)) _ _ _
    (aux_eq_lem_7203 hN hN')

end aux_sym_4249.AuxNs4096
