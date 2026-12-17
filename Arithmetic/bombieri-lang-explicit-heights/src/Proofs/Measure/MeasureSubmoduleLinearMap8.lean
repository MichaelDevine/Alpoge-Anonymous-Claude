module

public import Proofs.WittVector.MeasureWittSubmodule
public import Proofs.Measure.MeasurableMeasureSubmodule2
import Proofs.Submodule.SubmodulePrimeFilter
import Proofs.Submodule.SubmoduleZmodFilterEq
import Proofs.Measure.MeasurableMeasureFilter3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256

section Modules
variable {p m : ℕ}
abbrev aux_sym_251 (v : aux_sym_7019 p m) : aux_sym_10453 p m := Submodule.span _ {v}
def finsuppDef_46 (p m : ℕ) (k : ℕ →₀ ℤ) (c : ℤ) : aux_sym_10453 p m := Finsupp.supported _ _ {l | k l = c}
def AuxNs1569 (g : aux_sym_2902 p m) (k k' : ℕ →₀ ℤ) : Prop := ∀ c, aux_sym_192 g (finsuppDef_46 p m k c) = finsuppDef_46 p m k' c
def AuxNs5223 (k : ℕ →₀ ℤ) (N : aux_sym_10453 p m) : Prop := N = ⨆ c, N ⊓ finsuppDef_46 p m k c
def auxDef_6287 (a : ℕ) (u : aux_sym_7019 p m) : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m :=
  LinearMap.id + (Finsupp.lapply a).smulRight (u.erase a)
theorem aux_eq_lem_16114 (a : ℕ) (u v : aux_sym_7019 p m) : auxDef_6287 a u v = v + v a • u.erase a := rfl
theorem aux_eq_lem_7957 (a : ℕ) (u v : aux_sym_7019 p m) : auxDef_6287 a (-u) (auxDef_6287 a u v) = v := by simp [aux_eq_lem_16114]
def aux_sym_6009 (a : ℕ) (u : aux_sym_7019 p m) : aux_sym_2902 p m :=
  ⟨{ auxDef_6287 a u with
      invFun := auxDef_6287 a (-u), left_inv := aux_eq_lem_7957 a u, right_inv := fun v => by simpa using aux_eq_lem_7957 a (-u) v },
    (eventually_gt_atTop a).mono fun l hl => by
      change auxDef_6287 a u _ = _
      simp [aux_eq_lem_16114, Finsupp.single_eq_of_ne hl.ne]⟩
theorem aux_eq_lem_14912 (a : ℕ) (u v : aux_sym_7019 p m) : (aux_sym_6009 a u).1 v = v + v a • u.erase a := rfl
theorem aux_eq_lem_789 (a : ℕ) (u u' : aux_sym_7019 p m) : aux_sym_6009 a (u + u') = aux_sym_6009 a u * aux_sym_6009 a u' := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change _ = (aux_sym_6009 a u).1 ((aux_sym_6009 a u').1 v)
  simp only [aux_eq_lem_14912, Finsupp.erase_add, smul_add, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_same,
    _root_.smul_zero, add_zero]
  abel
theorem aux_eq_lem_4014 (a : ℕ) : aux_sym_6009 a (0 : aux_sym_7019 p m) = 1 := Subtype.ext (LinearEquiv.ext fun v => by simp [aux_eq_lem_14912])
theorem aux_iff_lem_1533 {a : ℕ} {v : aux_sym_7019 p m} : v ∈ hyp (1 : aux_sym_2902 p m) a ↔ v a = 0 := SubmoduleFilterNs.aux_iff_lem_1179
def aux_sym_3763 (a : ℕ) : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m := LinearMap.id - (Finsupp.lsingle a).comp (Finsupp.lapply a)
def aux_sym_4184 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : aux_sym_10453 p m := aux_sym_251 (p ^ i • (aux_sym_253 a + s • aux_sym_253 b)) ⊔ aux_sym_251 (p ^ (i + 1) • aux_sym_253 b)
end Modules

variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}

namespace AuxNs2134
def a : aux_sym_2902 p m →* AuxNs723 (Ω.Sub Unit) := auxDef_12723 X.act
theorem aux_eq_lem_3935 (g : aux_sym_2902 p m) {N : aux_sym_10453 p m} (h : AuxNs3625 N) : X.a g • X.ζ N = X.ζ (aux_sym_192 g N) := X.aux_sym_2144 g N h
def auxDef_9838 (g : aux_sym_2902 p m) (N : AuxNs5727 Ω) : AuxNs5727 Ω := N.map (X.act.aux_lem_29522 g)
theorem aux_eq_lem_7418 (g : aux_sym_2902 p m) (N : AuxNs5727 Ω) (D : ℕ) (t : (aux_sym_7932 p)ˣ) :
    X.a g * auxDef_4375 (N.tor p D t) = auxDef_4375 ((X.auxDef_9838 g N).tor p D t) * X.a g := by
  rw [a, aux_eq_lem_10919, N.aux_eq_lem_6581 (X.act.aux_lem_29522 g)]; rfl
theorem aux_lem_2104 {g : aux_sym_2902 p m} {N : AuxNs5727 Ω} {y : ℕ → ι → Ω.F} (h : AuxNs3780 N p y) :
    AuxNs3780 (X.auxDef_9838 g N) p fun D i => X.a g • y D i :=
  h.imp fun _ hc => hc.mono fun _ hD i => (AuxNs5727.aux_sym_122.aux_iff_lem_23 (X.act.aux_lem_29522 g)).2 (hD i)

theorem aux_lem_17618 {A A' : aux_sym_10453 p m} (hA : A.FG) (hA' : AuxNs3202 A') (h : IsCompl A A') : aux_sym_6440.aux_sym_9799 (X.ζ A) (X.ζ A') :=
  X.aux_sym_8186.toAuxStruct90.aux_sym_2786 (.inl hA) (.inr hA') h
def aux_sym_9828 {A A' : aux_sym_10453 p m} (hA : A.FG) (hA' : AuxNs3202 A') (h : IsCompl A A') : AuxNs5727 Ω := ⟨_, _, X.aux_lem_17618 hA hA' h⟩
theorem aux_lem_21656 {A A' N : aux_sym_10453 p m} (hA : A.FG) (hA' : AuxNs3202 A') (h : IsCompl A A') (hN : AuxNs3625 N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : (X.aux_sym_9828 hA hA' h).AuxNs5301 (X.ζ N) := X.aux_sym_8186.toAuxStruct90.aux_sym_10934 hA hA' h hN e
theorem aux_eq_lem_8038 {N N' : aux_sym_10453 p m} (h : AuxNs3625 N) (h' : AuxNs3625 N') (d : Disjoint N N') :
    X.ζ (N ⊔ N') = X.ζ N ⊞₂ X.ζ N' := (X.aux_sym_8186.toAuxStruct90.aux_eq_lem_3050 h h' d).symm
private theorem aux_eq_lem_814 {a : ℕ} {v w : aux_sym_7019 p m} (aux_sym_6589 : v a = 1) (hw : w a = 1) :
    (X.ζ (aux_sym_251 v)).aux_decl_3 = (X.ζ (aux_sym_251 w)).aux_decl_3 := by
  have aux_sym_2786 := fun {v : aux_sym_7019 p m} (h : v a = 1) =>
    X.aux_lem_17618 (Submodule.fg_span_singleton v) (SubmoduleFilterNs.aux_lem_3249 a) (SubmoduleFilterNs.aux_lem_3289 h)
  rw [(aux_sym_2786 aux_sym_6589).symm.aux_decl_3, (aux_sym_2786 hw).symm.aux_decl_3]
theorem aux_eq_lem_16225 {a : ℕ} {v : aux_sym_7019 p m} (h : v a = 1) : (X.ζ (aux_sym_251 v)).aux_decl_3 = (X.ζ (aux_sym_251 (aux_sym_253 0))).aux_decl_3 := by
  rcases eq_or_ne a 0 with rfl | ne
  · exact X.aux_eq_lem_814 h (by simp)
  · exact (X.aux_eq_lem_814 (w := aux_sym_253 0 + aux_sym_253 a) h (by simp [ne])).trans (X.aux_eq_lem_814 (a := 0) (by simp [ne]) (by simp))
theorem aux_sym_6054 (c : ℝ) : (X.ζ (aux_sym_251 (aux_sym_253 0))).aux_decl_3 {c} = 0 := by
  have fg : (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p m)).FG := Submodule.fg_span_singleton _
  refine X.aux_sym_8186.aux_decl_256 (.inl fg) (fun h0 => ?_) c
  have len : auxDef_5109 (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p m)) ⊥ = (m + 1 : ℕ) := by
    rw [aux_sym_251, ← aux_eq_lem_2083]
    exact aux_eq_lem_9765 (aux_lem_20529 1 0) le_rfl
  have sq := X.aux_sym_8186.toAuxStruct90.aux_eq_lem_13490 fg
  rw [h0, len, aux_eq_zero_lem_2150, zero_pow two_ne_zero] at sq
  exact (mul_pos X.aux_sym_8186.pos (by positivity)).ne sq

theorem aux_lem_32137 : ∃ C : AuxNs3234 (ℕ → ℝ) (Ω.Sub Unit), ∀ l c,
    C.cell {x | c ≤ x l} = (X.ζ (aux_sym_251 (aux_sym_253 l))).step c ∧ C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.aux_sym_8186.toAuxStruct90.aux_lem_5288 1).aux_lem_32137.imp fun _ h => h.1
def C : AuxNs3234 (ℕ → ℝ) (Ω.Sub Unit) := X.aux_lem_32137.choose
def _root_.aux_sym_4249.AuxNs4096.aux_sym_378 (k : ℕ →₀ ℤ) (x : ℕ → ℝ) : ℝ := k.sum fun l c => c * x l
private theorem aux_le_lem_9328 (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ x l} = (X.ζ (aux_sym_251 (aux_sym_253 l))).step c :=
  (X.aux_lem_32137.choose_spec l c).1
private theorem aux_le_lem_8951 (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.aux_lem_32137.choose_spec l c).2
private theorem aux_lem_11381 : aux_sym_378 0 = 0 := funext fun _ => Finsupp.sum_zero_index
private theorem aux_eq_lem_16126 (a : ℕ) : aux_sym_378 (Finsupp.single a 1) = fun x => x a := by
  funext x
  simp [aux_sym_378]
private theorem aux_sym_4866 (k k' : ℕ →₀ ℤ) : aux_sym_378 (k + k') = aux_sym_378 k + aux_sym_378 k' :=
  funext fun _ => Finsupp.sum_add_index' (by simp) (by simp [add_mul])
private theorem aux_sym_3983 (c : ℤ) (k : ℕ →₀ ℤ) : aux_sym_378 (c • k) = fun x => c * aux_sym_378 k x := by
  funext x
  rw [aux_sym_378, Finsupp.sum_smul_index' (by simp), aux_sym_378, Finsupp.mul_sum]
  simp [mul_assoc]
private theorem aux_eq_lem_11207 (k : ℕ →₀ ℤ) : aux_sym_378 (-k) = -aux_sym_378 k := by
  funext x
  simpa using congrFun (aux_sym_3983 (-1) k) x
theorem aux_lem_16681 (k : ℕ →₀ ℤ) : AuxNs3779 X.C (aux_sym_378 k) :=
  ⟨Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).const_mul _, memLp_finsetSum _ fun l _ =>
    (AuxNs6650.of_measurable_lem_8 X.C (measurable_pi_apply l) (X.aux_le_lem_9328 l)).const_mul _⟩
def aux_decl_439 (k : ℕ →₀ ℤ) : AuxNs5727 Ω := auxDef_1654 (X.aux_lem_16681 k)
def aux_sym_1545 (a : ℕ) : AuxNs5727 Ω := X.aux_decl_439 (Finsupp.single a 1)
private theorem aux_eq_lem_5726 {k : ℕ →₀ ℤ} {f : (ℕ → ℝ) → ℝ} (e : aux_sym_378 k = f) (hf : AuxNs3779 X.C f) : X.aux_decl_439 k = auxDef_1654 hf := by
  subst e
  rfl
private theorem submodule_eq_lem_17 (a : ℕ) :
    X.aux_sym_1545 a = X.aux_sym_9828 (Submodule.fg_span_singleton (aux_sym_253 a)) (SubmoduleFilterNs.aux_lem_3249 a) (SubmoduleFilterNs.aux_lem_3289 (by simp)) :=
  (X.aux_eq_lem_5726 (aux_eq_lem_16126 a) (aux_eq_lem_16126 a ▸ X.aux_lem_16681 _)).trans (aux_eq_lem_10715 _ (X.aux_le_lem_9328 a) (X.aux_le_lem_8951 a))
private theorem aux_eq_lem_11225 (k k' : ℕ →₀ ℤ) :
    (X.aux_decl_439 (k + k')).up = (X.aux_decl_439 k).up ⊞₂ (X.aux_decl_439 k').up ∧ (X.aux_decl_439 (k + k')).aux_sym_9054 = (X.aux_decl_439 k).aux_sym_9054 ⊞₂ (X.aux_decl_439 k').aux_sym_9054 := by
  rw [X.aux_eq_lem_5726 (aux_sym_4866 k k') ((X.aux_lem_16681 k).add (X.aux_lem_16681 k'))]
  have e := (X.aux_lem_16681 k).mem.toLp_add (X.aux_lem_16681 k').mem
  exact ⟨(congrArg X.C.aux_sym_5807 e).trans (X.C.aux_lem_8687 _ _),
    (congrArg (fun f => X.C.aux_sym_5807 (-f)) e).trans ((congrArg X.C.aux_sym_5807 (neg_add _ _)).trans (X.C.aux_lem_8687 _ _))⟩
private theorem aux_eq_zero_lem_30 : (X.aux_decl_439 0).up = 0 ∧ (X.aux_decl_439 0).aux_sym_9054 = 0 := by
  rw [X.aux_eq_lem_5726 aux_lem_11381 ⟨measurable_zero, .zero⟩]
  exact ⟨X.C.aux_sym_621, (congrArg X.C.aux_sym_5807 neg_zero).trans X.C.aux_sym_621⟩
theorem aux_eq_lem_13061 (a : ℕ) : (X.aux_sym_1545 a).up = X.ζ (aux_sym_251 (aux_sym_253 a)) := congrArg AuxNs5727.up (X.submodule_eq_lem_17 a)
theorem aux_eq_lem_3632 (a : ℕ) : (X.aux_sym_1545 a).aux_sym_9054 = X.ζ (hyp 1 a) := congrArg AuxNs5727.aux_sym_9054 (X.submodule_eq_lem_17 a)
private theorem eq_of_finset_lem_290 (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.aux_decl_439 k).up = X.ζ (SubmoduleFilterNs.co p m s) ∧ (X.aux_decl_439 k).aux_sym_9054 = X.ζ (SubmoduleFilterNs.co p m (s : Set ℕ)ᶜ) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl : k = 0 := Finsupp.ext (by simpa using hk)
    simpa [SubmoduleFilterNs.co, X.aux_sym_8186.bot, X.aux_sym_8186.top] using X.aux_eq_zero_lem_30
  | insert a s ha ih =>
    have split : k = Finsupp.single a 1 + k.erase a := by
      rw [← show k a = 1 by simp [hk], Finsupp.single_add_erase]
    obtain ⟨up, aux_sym_9054⟩ := ih (k := k.erase a) fun l => by
      rcases eq_or_ne l a with rfl | ne
      · simp [ha]
      · simp [hk, ne]
    have sub : ({a} : Set ℕ) ⊆ (s : Set ℕ)ᶜ := by simpa using ha
    rw [split, (X.aux_eq_lem_11225 _ _).1, (X.aux_eq_lem_11225 _ _).2, up, aux_sym_9054, ← aux_sym_1545, aux_eq_lem_13061, aux_eq_lem_3632, aux_sym_251, SubmoduleFilterNs.submodule_eq_lem_26, SubmoduleFilterNs.aux_eq_lem_16334,
      Finset.coe_insert, Set.insert_eq, Set.compl_union]
    constructor
    · rw [SubmoduleFilterNs.co, SubmoduleFilterNs.co, SubmoduleFilterNs.co, Finsupp.supported_union]
      exact X.aux_sym_8186.toAuxStruct90.aux_eq_lem_3050 (.inl (by simpa using SubmoduleFilterNs.of_finset_lem_280 {a})) (.inl (SubmoduleFilterNs.of_finset_lem_280 s))
        (Finsupp.disjoint_supported_supported (Set.subset_compl_iff_disjoint_right.1 sub))
    · rw [SubmoduleFilterNs.co, SubmoduleFilterNs.co, SubmoduleFilterNs.co, Finsupp.supported_inter]
      exact X.aux_sym_8186.toAuxStruct90.aux_eq_lem_8211 (.inr (SubmoduleFilterNs.aux_lem_1066 (by simp))) (.inr (SubmoduleFilterNs.aux_lem_1066 (by simp)))
        ((SubmoduleFilterNs.aux_lem_29568 {a}).symm.codisjoint.mono_right (Finsupp.supported_mono sub))
theorem eq_of_finset_lem_279 (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.aux_decl_439 k).up = X.ζ (finsuppDef_46 p m k 1) ∧ (X.aux_decl_439 k).aux_sym_9054 = X.ζ (finsuppDef_46 p m k 0) := by
  have one : {l | k l = 1} = (s : Set ℕ) := by
    ext l
    simp [hk]
  have zero : {l | k l = 0} = (s : Set ℕ)ᶜ := by
    ext l
    simp [hk]
  rw [finsuppDef_46, finsuppDef_46, one, zero]
  exact X.eq_of_finset_lem_290 s hk
theorem aux_eq_lem_9714 : X.aux_sym_326 0 = X.aux_sym_1545 0 := AuxNs5727.ext (by simp [aux_eq_lem_13061, aux_sym_326]) (X.aux_eq_lem_3632 0).symm
theorem aux_eq_lem_7508 (k : ℕ →₀ ℤ) : X.aux_decl_439 (-k) = (X.aux_decl_439 k).aux_sym_191 := by
  rw [X.aux_eq_lem_5726 (aux_eq_lem_11207 k) ⟨(X.aux_lem_16681 k).aux_sym_8596.neg, (X.aux_lem_16681 k).mem.neg⟩]
  have e := (X.aux_lem_16681 k).mem.toLp_neg
  exact AuxNs5727.ext (congrArg X.C.aux_sym_5807 e) ((congrArg (fun f => X.C.aux_sym_5807 (-f)) e).trans (congrArg X.C.aux_sym_5807 (neg_neg _)))
theorem aux_lem_31164 (k k' : ℕ →₀ ℤ) : (X.aux_decl_439 k).AuxNs5301 (X.aux_decl_439 k').up ∧ (X.aux_decl_439 k).AuxNs5301 (X.aux_decl_439 k').aux_sym_9054 :=
  ⟨X.C.aux_lem_4040 _ _, X.C.aux_lem_4040 _ _⟩
private theorem aux_eq_lem_12988 (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) :
    ((SubmoduleFilterNs.co p m {l | k l = c}).FG ∧ AuxNs3202 (SubmoduleFilterNs.co p m {l | k l = c}ᶜ)) ∧
    (X.aux_decl_439 (SubmoduleFilterNs.aux_sym_294 k c)).up = X.ζ (SubmoduleFilterNs.co p m {l | k l = c}) ∧
      (X.aux_decl_439 (SubmoduleFilterNs.aux_sym_294 k c)).aux_sym_9054 = X.ζ (SubmoduleFilterNs.co p m {l | k l = c}ᶜ) := by
  have e : {l | k l = c} = (k.support.filter (k · = c) : Set ℕ) := by
    ext l
    simpa using fun h => h ▸ hc
  have mem : ∀ l, l ∈ k.support.filter (k · = c) ↔ k l = c := fun l => (Set.ext_iff.1 e l).symm
  rw [e]
  exact ⟨⟨SubmoduleFilterNs.of_finset_lem_280 _, SubmoduleFilterNs.aux_lem_1066 (by rw [compl_compl]; exact Finset.finite_toSet _)⟩,
    X.eq_of_finset_lem_290 _ fun l => by simp only [SubmoduleFilterNs.aux_eq_lem_15009 k hc, mem]⟩
private def auxDef_6834 (z : Ω.F) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | (X.aux_decl_439 k).AuxNs5301 z}
  zero_mem' := by
    change aux_sym_6440.AuxNs5301 _ _ z
    rw [X.aux_eq_zero_lem_30.1, X.aux_eq_zero_lem_30.2]
    exact fun a => by simp [aux_sym_6440.AuxNs6352]
  add_mem' {k k'} h h' := by
    change aux_sym_6440.AuxNs5301 _ _ z
    rw [(X.aux_eq_lem_11225 k k').1, (X.aux_eq_lem_11225 k k').2]
    exact (X.aux_decl_439 k').aux_sym_2786.aux_lem_9525 (X.aux_decl_439 k).aux_sym_2786 (X.aux_lem_31164 k' k).1 (X.aux_lem_31164 k' k).2 h' h
  neg_mem' {k} h := by
    change (X.aux_decl_439 (-k)).AuxNs5301 z
    rw [aux_eq_lem_7508]
    exact aux_sym_6440.AuxNs5301.symm h
theorem aux_lem_28082 {k : ℕ →₀ ℤ} {N : aux_sym_10453 p m} (h : AuxNs3625 N) (e : AuxNs5223 k N) : (X.aux_decl_439 k).AuxNs5301 (X.ζ N) := by
  have mem : ∑ c ∈ k.frange, c • SubmoduleFilterNs.aux_sym_294 k c ∈ X.auxDef_6834 (X.ζ N) := sum_mem fun c hc => zsmul_mem (by
    obtain ⟨⟨fg, cof⟩, up, aux_sym_9054⟩ := X.aux_eq_lem_12988 k (Finsupp.mem_frange.1 hc).1
    change aux_sym_6440.AuxNs5301 _ _ _
    rw [up, aux_sym_9054]
    exact X.aux_lem_21656 fg cof (SubmoduleFilterNs.aux_lem_29568 _) h (SubmoduleFilterNs.eq_of_i_sup_lem_4 e c)) c
  rwa [SubmoduleFilterNs.sum_eq_lem_914 k subset_rfl] at mem
theorem aux_lem_18250 (k k' : ℕ →₀ ℤ) (f : ℝ → aux_sym_7932 p) : (X.aux_decl_439 k).AuxNs4985 ((X.aux_decl_439 k').aux_sym_262 f) :=
  AuxNs5727.aux_lem_32259 (X.aux_lem_31164 k k').1 (X.aux_lem_31164 k k').2 f
private def auxDef_3823 (g : aux_sym_2902 p m) : AddSubgroup ((ℕ →₀ ℤ) × (ℕ →₀ ℤ)) where
  carrier := {q | X.auxDef_9838 g (X.aux_decl_439 q.1) = X.aux_decl_439 q.2}
  zero_mem' := AuxNs5727.ext ((congrArg (X.act.aux_sym_4638 g) X.aux_eq_zero_lem_30.1).trans ((X.act.aux_eq_zero_lem_919 g).trans X.aux_eq_zero_lem_30.1.symm))
    ((congrArg (X.act.aux_sym_4638 g) X.aux_eq_zero_lem_30.2).trans ((X.act.aux_eq_zero_lem_919 g).trans X.aux_eq_zero_lem_30.2.symm))
  add_mem' {q q'} h h' := by
    have up : ∀ {N N'}, X.auxDef_9838 g N = N' → X.act.aux_sym_4638 g N.up = N'.up := congrArg AuxNs5727.up
    have aux_sym_9054 : ∀ {N N'}, X.auxDef_9838 g N = N' → X.act.aux_sym_4638 g N.aux_sym_9054 = N'.aux_sym_9054 := congrArg AuxNs5727.aux_sym_9054
    refine AuxNs5727.ext ?_ ?_
    · change X.act.aux_sym_4638 g (X.aux_decl_439 (q.1 + q'.1)).up = (X.aux_decl_439 (q.2 + q'.2)).up
      rw [(X.aux_eq_lem_11225 _ _).1, (X.aux_eq_lem_11225 _ _).1, X.act.aux_eq_lem_15705, up h, up h']
    · change X.act.aux_sym_4638 g (X.aux_decl_439 (q.1 + q'.1)).aux_sym_9054 = (X.aux_decl_439 (q.2 + q'.2)).aux_sym_9054
      rw [(X.aux_eq_lem_11225 _ _).2, (X.aux_eq_lem_11225 _ _).2, X.act.aux_eq_lem_15705, aux_sym_9054 h, aux_sym_9054 h']
  neg_mem' {q} h := by
    change X.auxDef_9838 g (X.aux_decl_439 (-q.1)) = X.aux_decl_439 (-q.2)
    rw [aux_eq_lem_7508, aux_eq_lem_7508]
    exact congrArg AuxNs5727.aux_sym_191 h
private theorem aux_mem_lem_1856 {g : aux_sym_2902 p m} {k k' : ℕ →₀ ℤ} (h : AuxNs1569 g k k') (c : ℤ) :
    (SubmoduleFilterNs.aux_sym_294 k c, SubmoduleFilterNs.aux_sym_294 k' c) ∈ X.auxDef_3823 g := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [SubmoduleFilterNs.aux_eq_zero_lem_1016, SubmoduleFilterNs.aux_eq_zero_lem_1016]
    exact zero_mem _
  obtain ⟨⟨fg, cof⟩, up, aux_sym_9054⟩ := X.aux_eq_lem_12988 k hc
  obtain ⟨-, up', h_step_32349⟩ := X.aux_eq_lem_12988 k' hc
  have off : aux_sym_192 g (SubmoduleFilterNs.co p m {l | k l = c}ᶜ) = SubmoduleFilterNs.co p m {l | k' l = c}ᶜ := by
    rw [SubmoduleFilterNs.aux_lem_29386, SubmoduleFilterNs.aux_lem_29386, aux_sym_192, Submodule.map_iSup]
    exact iSup_congr fun c' => h c'
  refine AuxNs5727.ext ?_ ?_
  · change X.act.aux_sym_4638 g (X.aux_decl_439 (SubmoduleFilterNs.aux_sym_294 k c)).up = (X.aux_decl_439 (SubmoduleFilterNs.aux_sym_294 k' c)).up
    rw [up, up', X.aux_sym_2144 g _ (.inl fg)]
    exact congrArg X.ζ (h c)
  · change X.act.aux_sym_4638 g (X.aux_decl_439 (SubmoduleFilterNs.aux_sym_294 k c)).aux_sym_9054 = (X.aux_decl_439 (SubmoduleFilterNs.aux_sym_294 k' c)).aux_sym_9054
    rw [aux_sym_9054, h_step_32349, X.aux_sym_2144 g _ (.inr cof), off]
theorem aux_eq_lem_11588 {g : aux_sym_2902 p m} {k k' : ℕ →₀ ℤ} (h : AuxNs1569 g k k') : X.auxDef_9838 g (X.aux_decl_439 k) = X.aux_decl_439 k' := by
  have mem : ∑ c ∈ k.frange ∪ k'.frange, c • (SubmoduleFilterNs.aux_sym_294 k c, SubmoduleFilterNs.aux_sym_294 k' c) ∈ X.auxDef_3823 g :=
    sum_mem fun c _ => zsmul_mem (X.aux_mem_lem_1856 h c) c
  have e : ∑ c ∈ k.frange ∪ k'.frange, c • (SubmoduleFilterNs.aux_sym_294 k c, SubmoduleFilterNs.aux_sym_294 k' c) = (k, k') :=
    Prod.ext (Prod.fst_sum.trans (SubmoduleFilterNs.sum_eq_lem_914 k Finset.subset_union_left))
      (Prod.snd_sum.trans (SubmoduleFilterNs.sum_eq_lem_914 k' Finset.subset_union_right))
  rwa [e] at mem
theorem aux_eq_lem_7777 {g : aux_sym_2902 p m} (h : aux_sym_192 g (hyp 1 0) = hyp 1 0) {u : aux_sym_7019 p m} (hu : g.1 (aux_sym_253 0) = aux_sym_253 0 + u.erase 0)
    (v : aux_sym_7019 p m) : X.auxDef_9838 g (X.aux_sym_326 v) = X.aux_sym_326 (u + g.1 (v.erase 0)) := by
  have off : g.1 (v.erase 0) 0 = 0 :=
    aux_iff_lem_1533.1 (h.le (Submodule.mem_map_of_mem (aux_iff_lem_1533.2 Finsupp.erase_same)))
  have e : g.1 (aux_sym_253 0 + v.erase 0) = aux_sym_253 0 + (u + g.1 (v.erase 0)).erase 0 := by
    rw [map_add, hu, Finsupp.erase_add, Finsupp.erase_of_notMem_support (f := g.1 _) (by simpa using off), add_assoc]
  refine AuxNs5727.ext ?_ ?_
  · refine (X.aux_sym_2144 g _ (.inl (Submodule.fg_span_singleton _))).trans (congrArg X.ζ ?_)
    rw [aux_sym_192, Submodule.map_span, Set.image_singleton]
    exact congrArg aux_sym_251 e
  · exact (X.aux_sym_2144 g _ (.inr (SubmoduleFilterNs.aux_lem_3249 0))).trans (congrArg X.ζ h)
theorem aux_lem_5386 (v : aux_sym_7019 p m) {N : aux_sym_10453 p m} (h : AuxNs3625 N) (hN : N ≤ hyp 1 0) : (X.aux_sym_326 v).AuxNs5301 (X.ζ N) :=
  X.aux_sym_8186.toAuxStruct90.aux_lem_31647 (Submodule.fg_span_singleton _) (SubmoduleFilterNs.aux_lem_3249 0) (SubmoduleFilterNs.aux_lem_3289 (by simp)) h (.inr hN)

variable {X} {k k' : ℕ →₀ ℤ} {y : ℕ → ι → Ω.F}
theorem aux_lem_9764 (h : AuxNs3780 (X.aux_decl_439 k) p y) (h' : AuxNs3780 (X.aux_decl_439 k') p y) : AuxNs3780 (X.aux_decl_439 (k + k')) p y := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.aux_eq_lem_5726 (aux_sym_4866 k k') ((X.aux_lem_16681 k).add (X.aux_lem_16681 k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i => aux_lem_19197 _ _ (hD.1 i) (hD.2 i)⟩
theorem aux_lem_18005 (h : AuxNs3780 (X.aux_decl_439 k) p y) : AuxNs3780 (X.aux_decl_439 (-k)) p y := X.aux_eq_lem_7508 k ▸ h.aux_sym_191
theorem aux_lem_31312 (h : AuxNs3780 (X.aux_decl_439 k) p y) (h' : AuxNs3780 (X.aux_decl_439 k') p y) (t : ι → (aux_sym_7932 p)ˣ) :
    AuxNs2139 p (fun D i => auxDef_4375 ((X.aux_decl_439 (k + k')).tor p D (t i)) • y D i)
      fun D i => auxDef_4375 ((X.aux_decl_439 k).tor p D (t i) * (X.aux_decl_439 k').tor p D (t i)) • y D i := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.aux_eq_lem_5726 (aux_sym_4866 k k') ((X.aux_lem_16681 k).add (X.aux_lem_16681 k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i =>
    aux_lem_31851 _ _ (Fact.out : p.Prime).ne_zero (hD.1 i) (hD.2 i) (t i)⟩
theorem aux_lem_3572 {y : Ω.F} (e : ℕ) (h : AuxNs3780 (X.aux_decl_439 ((p ^ e : ℤ) • k)) p fun _ (_ : Unit) => y) :
    AuxNs3780 (X.aux_decl_439 k) p fun _ (_ : Unit) => y := by
  have aux_sym_441 : aux_sym_378 ((p ^ e : ℤ) • k) = fun x => (p : ℝ) ^ e * aux_sym_378 k x := by
    rw [aux_sym_3983]
    norm_cast
  rw [X.aux_eq_lem_5726 aux_sym_441 ((X.aux_lem_16681 k).mul _)] at h
  obtain ⟨c, h⟩ := h
  obtain ⟨D₀, h⟩ := eventually_atTop.1 h
  refine ⟨c * (p : ℝ) ^ e, (eventually_ge_atTop (D₀ + e)).mono fun D hD i => ?_⟩
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hD)
  exact aux_lem_18706 _ (Fact.out : p.Prime).ne_zero e (h D (le_of_add_le_add_right hD) i)
end AuxNs2134

end aux_sym_4249.AuxNs4096
