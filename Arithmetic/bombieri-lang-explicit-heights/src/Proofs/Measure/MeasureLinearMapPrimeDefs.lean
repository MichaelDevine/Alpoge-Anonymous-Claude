module

public import Proofs.Measure.MeasureMatrixSubgroup2
public import Proofs.Measure.MeasureMatrixLinearMapDefs
import Proofs.Measure.MeasureFilterNnrealMem
import Proofs.Measure.MeasureTendstoNhds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
def approx (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : ℕ → AuxNs6406 p := (aux_lem_14989 ι).choose
structure AuxNs466 (ι : ℕ ↪ ℕ) (S T : AuxNs3481 K (AuxNs6406 p)) where
  E : Ext S T
  E' : Ext S (T.aux_sym_81 (aux_sym_1669 p ι))
  eventually_filter_fld : ∀ x y t, (∀ᶠ n in atTop, aux_sym_6129 (S.src.a.aux_sym_4638 (approx p ι n) x) y = t) → aux_sym_6129 (E'.i.aux_sym_4638 x) (E.i.aux_sym_4638 y) = t
  eventually_filter_fld_2 : ∀ x y t, (∀ᶠ n in atTop, aux_sym_6129 (S.tgt.a.aux_sym_4638 (approx p ι n) x) y = t) → aux_sym_6129 (E'.i'.aux_sym_4638 x) (E.i'.aux_sym_4638 y) = t
private theorem eventually_filter_eq_lem_7 (ι : ℕ ↪ ℕ) (v) : ∀ᶠ n in atTop, (approx p ι n).1 v = aux_sym_2184 ι v :=
  (aux_lem_14989 ι).choose_spec.1 v
private theorem eventually_filter_eq_lem_34 (ι : ℕ ↪ ℕ) {φ} (h : AuxNs5229 p φ) : ∀ᶠ n in atTop, aux_decl_593 (approx p ι n) φ = aux_decl_995 ι φ :=
  (aux_lem_14989 ι).choose_spec.2.1 φ h
private theorem eventually_filter_eq_lem_2 (ι : ℕ ↪ ℕ) (g) :
    ∀ᶠ n in atTop, approx p ι n * g * (approx p ι n)⁻¹ = aux_sym_1669 p ι g := (aux_lem_14989 ι).choose_spec.2.2.1 g
theorem aux_lem_3381 (ι : ℕ ↪ ℕ) (S : AuxNs3481 K (AuxNs6406 p)) : ∃ T, Nonempty (AuxNs466 ι S T) := by
  obtain ⟨T, ⟨E⟩⟩ := aux_exists_lem_128 (hyperfilter ℕ) S
  have conj := fun g => Nat.hyperfilter_le_atTop (eventually_filter_eq_lem_2 (p := p) ι g)
  obtain ⟨j, hj⟩ := AuxNs1069.aux_lem_2244 ⟨E.U, E.act⟩ (approx p ι) (aux_sym_1669 p ι) conj
  obtain ⟨j', hj'⟩ := AuxNs1069.aux_lem_2244 ⟨E.U', E.act'⟩ (approx p ι) (aux_sym_1669 p ι) conj
  have comm : ∀ x, T.d.aux_sym_4638 (j.aux_sym_4638 x) = j'.aux_sym_4638 (S.d.aux_sym_4638 x) := fun x => by
    rw [(hj x).2, (hj' _).2, E.aux_eq_lem_6384 (hj x).1]
    exact congrArg _ (funext fun n => S.d.aux_eq_lem_14431 _ x)
  refine ⟨T, ⟨E.toExt, ⟨j, j', comm⟩, fun x y t h => ?_, fun x y t h => ?_⟩⟩
  · rw [(hj x).2, E.aux_eq_lem_9457]
    exact tendsto_nhds_unique (E.U.tendsto_nhds_lem_260 (fun _ => S.src.one) (hj x).1 (AuxNs458.const y))
      (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ e => e.symm)))
  · rw [(hj' x).2, E.aux_eq_lem_2926]
    exact tendsto_nhds_unique (E.U'.tendsto_nhds_lem_260 (fun _ => S.tgt.one) (hj' x).1 (AuxNs458.const y))
      (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ e => e.symm)))
section numberFieldFinrankFinsetDef_5
variable {ι : ℕ ↪ ℕ} {O P : AuxNs12 K (AuxNs6406 p)} (i : AuxNs651 O.a P.a) (j : AuxNs651 O.a (P.a.comp (aux_sym_1669 p ι)))
  (h : ∀ x y t, (∀ᶠ n in atTop, aux_sym_6129 (O.a.aux_sym_4638 (approx p ι n) x) y = t) → aux_sym_6129 (j.aux_sym_4638 x) (i.aux_sym_4638 y) = t)
include h
private theorem eq_of_eventually_filter_lem_8 {x y} (e : ∀ᶠ n in atTop, O.a.aux_sym_4638 (approx p ι n) x = y) : j.aux_sym_4638 x = i.aux_sym_4638 y := by
  have prod := h x y (aux_sym_2804 y ^ 2) (e.mono fun n hn => by rw [hn, aux_sym_2604])
  obtain ⟨n, hn⟩ := e.exists
  have norm : aux_sym_2804 x = aux_sym_2804 y := hn ▸ (aux_eq_lem_7493 _ _ x).symm
  have sq := dist_lem (j.aux_sym_4638 x) (i.aux_sym_4638 y)
  rw [prod, AuxNs651.aux_sym_4638, AuxNs651.aux_sym_4638, aux_eq_lem_7493, aux_eq_lem_7493, norm] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (sq.trans (by ring)))
private theorem aux_lem_29113 (X : AuxNs112 O.a) : (X.aux_decl_668 j).Eqv ((X.aux_decl_668 i).aux_sym_81 ι) := by
  constructor
  · refine eq_of_eventually_filter_lem_8 i j h ((eventually_filter_eq_lem_7 ι (e p 0)).mono fun n hn => ?_)
    rw [X.fld_196 _ _ (aux_ne_zero_lem_5 0), hn]
  · refine eq_of_eventually_filter_lem_8 i j h ((eventually_filter_eq_lem_34 ι (aux_lem_23404 (p := p) 0)).mono fun n hn => ?_)
    exact (X.fld_2958 _ _ (aux_lem_23404 0)).trans (congrArg X.H hn)
end numberFieldFinrankFinsetDef_5
private theorem aux_eq_lem_2095 {M : aux_sym_3844.{0} K} (a : AuxStruct247 G M) (g : G) (x y : M.F) :
    aux_sym_6129 (a.aux_sym_4638 g x) y = aux_sym_6129 x (a.aux_sym_4638 g⁻¹ y) := by
  conv_lhs => rw [← AuxStruct247.aux_eq_lem_5438 (a := a) y, ← mul_inv_cancel g, AuxStruct247.aux_eq_lem_7609]
  exact aux_eq_lem_5471 _ _ _ _
namespace AuxNs466
variable {ι : ℕ ↪ ℕ} {S T : AuxNs3481 K (AuxNs6406 p)} (σ : AuxNs466 ι S T)
theorem aux_decl_23 (X : AuxNs112 S.src.a) : (X.aux_decl_668 σ.E'.i).Eqv ((X.aux_decl_668 σ.E.i).aux_sym_81 ι) :=
  aux_lem_29113 σ.E.i σ.E'.i σ.eventually_filter_fld X
theorem aux_lem_4862 (X : AuxNs112 S.tgt.a) : (X.aux_decl_668 σ.E'.i').Eqv ((X.aux_decl_668 σ.E.i').aux_sym_81 ι) :=
  aux_lem_29113 σ.E.i' σ.E'.i' σ.eventually_filter_fld_2 X
theorem aux_sym_7104 (X : AuxNs112 S.src.a) (n : ℕ) (A : S.src.M.Sub Unit)
    (h : ∀ v ψ, finsuppDef_53 p n v = 0 → AuxNs5229 p ψ → ψ v ≠ 0 → aux_sym_6440.AuxNs6352 (X.F v) (X.H ψ) A) (v ψ)
    (aux_sym_6589 : finsuppDef_53 p (ι n) v = 0) (hψ : AuxNs5229 p ψ) (h' : ψ v ≠ 0) :
    aux_sym_6440.AuxNs6352 ((X.aux_decl_668 σ.E.i).F v) ((X.aux_decl_668 σ.E.i).H ψ) (σ.E'.i.hom.app Unit A) := by
  have ne : v ≠ 0 := fun e => h' (by rw [e, map_zero])
  have zero : ∀ᶠ m in atTop, aux_sym_6129 (S.src.a.aux_sym_4638 (approx p ι m) (aux_sym_6440.aux_sym_294 A)) (X.F v) = 0 ∧
      aux_sym_6129 (S.src.a.aux_sym_4638 (approx p ι m) (aux_sym_6440.aux_sym_294 A)) (X.H ψ) = 0 := by
    filter_upwards [eventually_filter_eq_lem_34 ι (aux_lem_23404 (p := p) n)] with m hm
    rw [aux_eq_lem_2095, aux_eq_lem_2095, X.fld_196 _ _ ne, X.fld_2958 _ _ hψ]
    refine X.aux_eq_zero_lem_1982 (.inr (aux_lem_23404 n)) h ?_ (hψ.aux_decl_593 _) ?_
    · rw [← aux_eq_lem_6930, ← hm] at aux_sym_6589
      exact aux_sym_6589
    · exact fun e => h' ((congrArg ψ (LinearEquiv.symm_apply_apply _ v)).symm.trans e)
  rw [aux_sym_6440.AuxNs6352, ← aux_eq_lem_13055 _ (σ.E'.i.aux_sym_6360 Unit), AuxNs112.aux_eq_lem_16360, AuxNs112.aux_eq_lem_13074]
  exact (congrArg₂ (· + ·) (σ.eventually_filter_fld _ _ 0 (zero.mono fun _ e => e.1))
    (σ.eventually_filter_fld _ _ 0 (zero.mono fun _ e => e.2))).trans (add_zero 0)
end AuxNs466
def AuxNs651.auxDef_141 {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N} (i : AuxNs651 (a.comp (aux_sym_358 p)) b) :
    AuxNs651 a (b.comp (aux_sym_358 p)) where
  hom := i.hom
  aux_sym_6360 := i.aux_sym_6360
  aux_sym_2144 g ι _ S := by
    have h := i.aux_sym_2144 (aux_sym_358 p g) ι S
    simp only [AuxStruct247.comp, aux_eq_lem_14519] at h
    exact h
def Ext.auxDef_141 {S T : AuxNs3481 K (AuxNs6406 p)} (E : Ext (S.aux_sym_81 (aux_sym_358 p)) T) : Ext S (T.aux_sym_81 (aux_sym_358 p)) :=
  ⟨E.i.auxDef_141, E.i'.auxDef_141, E.comm⟩
theorem aux_eq_lem_10699 (O : AuxNs12 K G) (V : O.M.F) (hV : ∀ g, O.a.aux_sym_4638 g V = V) :
    ∃ (O' : AuxNs12 K G) (c : AuxNs1852 O.a O'.a) (V' : O'.M.F),
      aux_sym_3844.AuxNs2751 c.toAuxStruct334 V V' ∧ ∀ g, O'.a.aux_sym_4638 g V' = V' := AuxNs478.aux_eq_lem_10699 O V hV
theorem aux_lem_29265 {M N : aux_sym_3844.{0} K} {c : aux_sym_3844.AuxStruct334 M N} {V V'} (h : aux_sym_3844.AuxNs2751 c V V') {x x' : M.F}
    (ho : aux_sym_6440.aux_sym_9799 x x') (hk : aux_sym_6440.AuxNs5301 x x' V) : aux_sym_6440.aux_sym_9799 (c.aux_sym_4638 x) (c.aux_sym_4638 x') ∧
      aux_sym_6440.AuxNs5301 (c.aux_sym_4638 x) (c.aux_sym_4638 x') (c.aux_sym_4638 V) ∧ aux_sym_6440.AuxNs5301 (c.aux_sym_4638 x) (c.aux_sym_4638 x') V' := AuxNs478.aux_lem_29265 h ho hk
theorem aux_le_lem_7466 (S : AuxNs3481 K G) (b b' : S.src.M.F) (h : aux_sym_6440.aux_sym_9799 (S.d.aux_sym_4638 b) (S.d.aux_sym_4638 b'))
    (hb : ∀ g, S.src.a.aux_sym_4638 g b = b) (hb' : ∀ g, S.src.a.aux_sym_4638 g b' = b') :
    ∃ (T : AuxNs3481 K G) (E : Ext S T) (c : AuxNs1852 S.src.a T.src.a), aux_sym_3844.AuxNs2751 c.toAuxStruct334 b (E.i.aux_sym_4638 b') ∧
      (∀ x, aux_sym_6440.AuxNs5301 b b' x → c.aux_sym_4638 x = E.i.aux_sym_4638 x) ∧
      ∀ x, aux_sym_6129 (S.d.aux_sym_4638 x) (S.d.aux_sym_4638 b) ≤ aux_sym_6129 x b → aux_sym_6440.AuxNs5301 (S.d.aux_sym_4638 b) (S.d.aux_sym_4638 b') (S.d.aux_sym_4638 x) →
        T.d.aux_sym_4638 (c.aux_sym_4638 x) = E.i'.aux_sym_4638 (S.d.aux_sym_4638 x) := AuxNs478.aux_le_lem_7466 S b b' h hb hb'
theorem aux_lem_292 (O : ℕ → AuxNs12 K G) (d : ∀ n, AuxNs1852 (O n).a (O (n + 1)).a) :
    ∃ (Ω : AuxNs12 K G) (l : ∀ n, AuxNs1852 (O n).a Ω.a), (∀ n x, (l (n + 1)).aux_sym_4638 ((d n).aux_sym_4638 x) = (l n).aux_sym_4638 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).aux_sym_4638 (x m) ∧ y (m + 1) = (d m).aux_sym_4638 (y m) ∧ aux_sym_6129 (x m) (y m) = t) →
        aux_sym_6129 ((l n).aux_sym_4638 (x n)) ((l n).aux_sym_4638 (y n)) = t := AuxNs1069.aux_lem_292 O d
theorem aux_eq_lem_13631 (S : ℕ → AuxNs3481 K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : AuxNs3481 K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A :=
  AuxNs1069.aux_eq_lem_13631 S E

end aux_sym_4249.aux_sym_1256
