module

public import Proofs.Topology.ZmodPrimeFilter18
public import Proofs.Submodule.SubmoduleFilterFinsetEq
public import Proofs.ZMod.ZmodPrimeFinset4
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureLinearMapZmodEqZero3
public import Proofs.Measure.MeasureMatrixTendsto17
public import Proofs.Measure.MeasurableMeasureAlgHomDefs2
public import Proofs.Measure.MeasureSubmoduleLinearMap17
public import Proofs.Measure.MeasureAlgHomSubgroup2
public import Proofs.Submodule.SubmoduleZmodPrime5
public import Proofs.Matrix.MatrixLinIndepLinearMap4

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs6465

variable {p m : ℕ} [Fact p.Prime]

open Classical in
def aux_decl_666 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (L : aux_sym_7019 p m → AuxNs5727 M) (D : ℕ) : aux_sym_7019 p m → List (aux_sym_7019 p m × aux_sym_7932 p) → (aux_sym_340 M)ˣ
  | _, [] => 1
  | v, l :: u => if h : l.2 = 0 then aux_decl_666 L D v u else
      ((L v).tor p D (Units.mk0 _ h))⁻¹ * (L (v + l.1)).tor p D (Units.mk0 _ h) * aux_decl_666 L D (v + l.1) u

variable {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)

theorem aux_lem_24690 (D : ℕ) (v : aux_sym_7019 p m) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) : X.aux_sym_18 D v u = aux_decl_666 X.aux_sym_326 D v u := by
  induction u generalizing v with
  | nil => rfl
  | cons l u ih => simp only [AuxNs2134.aux_sym_18, aux_decl_666, ih]

theorem eq_of_list_lem_141 {M M' : aux_sym_3844.{0} (aux_sym_7932 p)} {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (hΦ : aux_sym_3844.AuxNs2400 Φ) (L : aux_sym_7019 p m → AuxNs5727 M)
    (D : ℕ) (v : aux_sym_7019 p m) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    Units.map (algHomDef_149 Φ).toMonoidHom (aux_decl_666 L D v u) = aux_decl_666 (fun w => AuxNs5727.map hΦ (L w)) D v u := by
  induction u generalizing v with
  | nil => exact map_one _
  | cons l u ih =>
    simp only [aux_decl_666]
    split_ifs
    · exact ih v
    · rw [map_mul, map_mul, map_inv, AuxNs5727.aux_eq_lem_6581, AuxNs5727.aux_eq_lem_6581, ih]

theorem eq_of_list_lem_34 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (L L' : aux_sym_7019 p m → AuxNs5727 M) (g : aux_sym_2902 p m) (P : AddSubmonoid (aux_sym_7019 p m))
    (hL : ∀ w ∈ P, L w = L' (g.1 w)) (D : ℕ) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) (hu : ∀ l ∈ u, l.1 ∈ P) :
    ∀ v ∈ P, aux_decl_666 L D v u = aux_decl_666 L' D (g.1 v) (u.map fun l => (g.1 l.1, l.2)) := by
  induction u with
  | nil => intro v _; rfl
  | cons l u ih =>
    intro v aux_sym_6589
    have ih := ih fun l hl => hu l (List.mem_cons_of_mem _ hl)
    have hl := add_mem aux_sym_6589 (hu l List.mem_cons_self)
    simp only [List.map_cons, aux_decl_666]
    split_ifs
    · exact ih v aux_sym_6589
    · rw [hL v aux_sym_6589, hL _ hl, ih _ hl, map_add]

theorem of_list_lem_30 (g : aux_sym_2902 p m) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) : aux_decl_350 (u.map fun l => (g.1 l.1, l.2)) = g.1 (aux_decl_350 u) := by
  rw [aux_decl_350, aux_decl_350, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

theorem mem_of_list_lem_16 {P : AddSubmonoid (aux_sym_7019 p m)} {u : List (aux_sym_7019 p m × aux_sym_7932 p)} (h : ∀ l ∈ u, l.1 ∈ P) : aux_decl_350 u ∈ P := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

theorem aux_lem_15979 (D : ℕ) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) : X.aux_sym_9569 D u = auxDef_4375 (X.aux_sym_18 D 0 u) • (X.aux_sym_326 (aux_decl_350 u)).up := by
  have h := X.eq_of_list_lem_135 D 0 u
  rwa [aux_eq_lem_4014, map_one, one_smul, zero_add] at h

theorem eq_of_list_lem_110 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {Φ : Ω.toAuxStruct26.Hom M.toAuxStruct26} (hΦ : aux_sym_3844.AuxNs2400 Φ) (D : ℕ)
    (u : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    aux_sym_2222 hΦ (X.aux_sym_9569 D u) = auxDef_4375 (aux_decl_666 (fun w => AuxNs5727.map hΦ (X.aux_sym_326 w)) D 0 u) • (AuxNs5727.map hΦ (X.aux_sym_326 (aux_decl_350 u))).up := by
  rw [aux_lem_15979, aux_eq_lem_3124, aux_lem_24690, eq_of_list_lem_141]
  rfl

theorem aux_eq_lem_3574 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {Φ : Ω.toAuxStruct26.Hom M.toAuxStruct26} (hΦ : aux_sym_3844.AuxNs2400 Φ) (g : aux_sym_2902 p m) (x : Ω.F) :
    aux_sym_2222 hΦ (X.a g • x) = aux_sym_2222 ((X.act.aux_lem_29522 g).comp hΦ) x :=
  aux_sym_6440.ext (funext fun _ => rfl)

theorem aux_lem_1363 {M M' M'' : aux_sym_3844.{0} (aux_sym_7932 p)} {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} {Ψ : M'.toAuxStruct26.Hom M''.toAuxStruct26}
    (hΦ : aux_sym_3844.AuxNs2400 Φ) (hΨ : aux_sym_3844.AuxNs2400 Ψ) (x : M.F) : aux_sym_2222 (hΦ.comp hΨ) x = aux_sym_2222 hΨ (aux_sym_2222 hΦ x) :=
  aux_sym_6440.ext (funext fun _ => rfl)

omit [Fact p.Prime] in
theorem aux_eq_lem_1531 {s : aux_sym_2902 p m} {i : ℕ} (hs : auxDef_2442 s i) {w : aux_sym_7019 p m} (h0 : w 0 = 0) (hi : w i = 0) :
    s.1 w = w := by
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hw := Finsupp.mem_support_iff.1 hl
  have h_step_17229 : l ≠ 0 := by rintro rfl; exact hw h0
  have hli : l ≠ i := by rintro rfl; exact hw hi
  have e := hs l
  rw [Equiv.swap_apply_of_ne_of_ne h_step_17229 hli] at e
  rw [← Finsupp.smul_single_one, map_smul]
  exact congrArg _ e

theorem aux_eq_lem_7398 {s : aux_sym_2902 p m} {i : ℕ} (hs : auxDef_2442 s i) : aux_sym_192 s (hyp 1 0) = hyp 1 i := by
  rw [aux_eq_lem_875, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, (hs l).symm⟩
    exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_right 0 i)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, ?_⟩
    · exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_left 0 i)
    · change s.1 (aux_sym_253 _) = aux_sym_253 l
      rw [hs, Equiv.swap_apply_self]

theorem aux_eq_lem_15380 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {φ : Ω.toAuxStruct26.Hom M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) (z : aux_sym_10453 p m → M.F)
    (hz : ∀ N, AuxNs3625 N → aux_sym_2222 hφ (X.ζ N) = z N) {s : aux_sym_2902 p m} {i : ℕ} (hs : auxDef_2442 s i) {w : aux_sym_7019 p m}
    (h0 : w 0 = 0) (hi : w i = 0) :
    aux_sym_2222 ((X.act.aux_lem_29522 s).comp hφ) (X.aux_sym_326 w).up = z (aux_sym_251 (aux_sym_253 i + w)) ∧
      aux_sym_2222 ((X.act.aux_lem_29522 s).comp hφ) (X.aux_sym_326 w).aux_sym_9054 = z (hyp 1 i) := by
  constructor
  · change aux_sym_2222 _ (X.ζ (aux_sym_251 (aux_sym_253 0 + w.erase 0))) = _
    rw [← aux_eq_lem_3574, X.aux_eq_lem_3935 s (.inl (Submodule.fg_span_singleton _)), aux_eq_lem_332, Set.image_singleton, map_add,
      Finsupp.erase_of_notMem_support (by simpa using h0), aux_eq_lem_1531 hs h0 hi, hs, Equiv.swap_apply_left]
    exact hz _ (.inl (Submodule.fg_span_singleton _))
  · change aux_sym_2222 _ (X.ζ (hyp 1 0)) = _
    rw [← aux_eq_lem_3574, X.aux_eq_lem_3935 s (.inr (SubmoduleFilterNs.aux_lem_3249 0)), aux_eq_lem_7398 hs]
    exact hz _ (.inr (SubmoduleFilterNs.aux_lem_3249 i))

omit [Fact p.Prime] in
theorem aux_eq_lem_4453 (ι : ℕ ↪ ℕ) (a b : aux_sym_7019 p m) : aux_sym_4243 ι (a + b) = aux_sym_4243 ι a + aux_sym_4243 ι b := by
  funext ω
  simp [aux_sym_4243, aux_sym_1256.aux_sym_198, Finsupp.sum_add_index', add_mul]

def auxDef_5582 (h : aux_sym_4202) (g : aux_sym_2902 p m) (ι : ℕ ↪ ℕ) (i : ℕ) : AddSubmonoid (aux_sym_7019 p m) where
  carrier := {w | w 0 = 0 ∧ w i = 0 ∧ g.1 w 0 = 0 ∧ g.1 w i = 0 ∧ aux_decl_574 h (aux_sym_4243 ι w) = aux_sym_4243 ι (g.1 w)}
  add_mem' := by
    rintro a b ⟨a0, aux_sym_5436, h_step_21362, h_step_2043, ha⟩ ⟨aux_sym_3389, bi, h_step_9354, h_step_22056, hb⟩
    refine ⟨by simp [a0, aux_sym_3389], by simp [aux_sym_5436, bi], by simp [h_step_21362, h_step_9354], by simp [h_step_2043, h_step_22056], ?_⟩
    rw [map_add, aux_eq_lem_4453, aux_eq_lem_4453, ← ha, ← hb]
    rfl
  zero_mem' := by
    refine ⟨rfl, rfl, by simp, by simp, ?_⟩
    simp only [map_zero]
    funext ω
    simp [aux_sym_4243, aux_sym_1256.aux_sym_198]

end AuxNs6465

open AuxNs6465 in
theorem aux_lem_15003 : AuxNs6465 := by
  intro h_step_29535 h_step_53511 p _ _ W _ D S U lam m hU hUI h_step_1921 ι Ω κ X φ hφ h_step_54397 h g s i E u hs aux_sym_8999 hu aux_sym_5070 hfix
  let K := (X.act.aux_lem_29522 s).comp hφ
  have hu' : ∀ l ∈ u, l.1 ∈ auxDef_5582 h g ι i := hu
  have hL : ∀ w ∈ auxDef_5582 h g ι i, AuxNs5727.map (K.comp (W.fld_1840 h)) (X.aux_sym_326 w) = AuxNs5727.map K (X.aux_sym_326 (g.1 w)) := by
    rintro w ⟨h0, hi, hg0, hgi, aux_sym_6589⟩
    obtain ⟨up, aux_sym_9054⟩ := aux_eq_lem_15380 X hφ _ h_step_54397 hs h0 hi
    obtain ⟨up', h_step_32349⟩ := aux_eq_lem_15380 X hφ _ h_step_54397 hs hg0 hgi
    refine AuxNs5727.ext ?_ ?_
    · change aux_sym_2222 (K.comp (W.fld_1840 h)) (X.aux_sym_326 w).up = aux_sym_2222 K (X.aux_sym_326 (g.1 w)).up
      rw [aux_lem_1363 K (W.fld_1840 h), up, up']
      have e := h_step_53511 p W D S U lam m hU hUI h_step_1921 ι h (aux_sym_253 i + w) (aux_sym_253 i + g.1 w) (m + 1)
        (aux_lem_21015 (l := i) (by simp [hi])) (aux_lem_21015 (l := i) (by simp [hgi])) le_rfl
        (by rw [aux_eq_lem_4453, aux_eq_lem_4453, ← aux_sym_6589]; exact congrArg (· + aux_decl_574 h (aux_sym_4243 ι w)) aux_sym_5070)
      rwa [aux_eq_lem_2083, aux_eq_lem_2083] at e
    · change aux_sym_2222 (K.comp (W.fld_1840 h)) (X.aux_sym_326 w).aux_sym_9054 = aux_sym_2222 K (X.aux_sym_326 (g.1 w)).aux_sym_9054
      rw [aux_lem_1363 K (W.fld_1840 h), aux_sym_9054, h_step_32349]
      exact hfix _ (h_step_29535 p W D S U lam m ι i hU hUI h_step_1921).2
  rw [aux_eq_lem_3574, aux_eq_lem_3574, show h • aux_sym_2222 K (X.aux_sym_9569 E u) = aux_sym_2222 (K.comp (W.fld_1840 h)) (X.aux_sym_9569 E u) from
    aux_sym_6440.ext (funext fun _ => rfl), eq_of_list_lem_110, eq_of_list_lem_110, eq_of_list_lem_34 _ (fun w => AuxNs5727.map K (X.aux_sym_326 w)) g _ hL E u hu' 0
    (zero_mem _), map_zero,
    of_list_lem_30, hL _ (mem_of_list_lem_16 hu')]

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
