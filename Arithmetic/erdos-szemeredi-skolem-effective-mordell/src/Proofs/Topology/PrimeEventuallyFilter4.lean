module
public import Proofs.Submodule.SubmodulePrimeFilterDefs
public import Proofs.Measure.MeasureMatrixZmod2
public import Proofs.Measure.MeasureMatrixLinearMap2
import Proofs.Submodule.SubmodulePrimeEventually
import Proofs.Submodule.SubmoduleLinearMapZmod6
import Proofs.Measure.MeasureMatrixSubmodule5

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} [W.IsDense] (S : aux_sym_10109 D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} (ok : AuxNs149 p γ lam)
namespace aux_sym_10109
include ok

theorem aux_lem_24436 (g : aux_sym_2902 p m) : AuxNs938 {y | Cone (S.aux_sym_10683 γ lam ι '' {N | AuxStruct11 g N}) y} := by
  refine ⟨.zero, fun c _ hx => .smul c hx, fun _ hx _ hy => .box hx hy, fun x hx y hy z hz => ?_⟩
  obtain ⟨d, aux_sym_1480, hx, hy, hz⟩ := ((eventually_filter_lem_23 g).and ((S.eventually_filter_mem_lem_11 ok hx).and
    ((S.eventually_filter_mem_lem_11 ok hy).and (S.eventually_filter_mem_lem_11 ok hz)))).exists
  exact (S.aux_lem_7489 ok aux_sym_1480).add x hx y hy z hz

theorem aux_lem_20461 (g : aux_sym_2902 p m) (y : W.M.F) (h : Cone (S.aux_sym_10683 γ lam ι '' {N | AuxStruct11 g N}) y) : AuxNs285 y :=
  let ⟨_, aux_sym_1480, hy⟩ := ((eventually_filter_lem_23 g).and (S.eventually_filter_mem_lem_11 ok h)).exists
  S.aux_lem_11911 ok aux_sym_1480 hy

theorem aux_lem_18324 (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o, aux_sym_6440.aux_sym_9799 (S.aux_sym_10683 γ lam ι (aux_decl_292 (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) j)) o ∧
    ∀ N, (∃ j' ≤ j, N = aux_decl_292 (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) j') ∨ AuxNs6004 1 l N →
      aux_sym_6440.AuxNs5301 (S.aux_sym_10683 γ lam ι (aux_decl_292 (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) j)) o (S.aux_sym_10683 γ lam ι N) := by
  have line : ∀ j' ≤ j, S.aux_sym_10683 γ lam ι (aux_decl_292 (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) j') = S.G γ (m + 1) j' (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) :=
    fun j' h => (S.aux_eq_lem_9022 (aux_lem_21026 _ _)).trans (S.aux_eq_lem_15536 ok.pf aux_lem_29658 (h.trans hj))
  obtain ⟨o, aux_sym_2786, hN, on, aux_sym_10934⟩ := S.aux_le_lem_3198 (ι := ι) ok l hj
  rw [line j le_rfl]
  refine ⟨o, aux_sym_2786, ?_⟩
  rintro N (⟨j', h, rfl⟩ | off)
  · exact line j' h ▸ aux_sym_10934 j' h
  · obtain ⟨d, hd⟩ := S.aux_exists_lem_318 (ι := ι) ok off
    have aux_sym_2841 := S.aux_sym_10068 ok.pf hj
    have h_step_19418 := (aux_sym_2841.eqv.aux_sym_35 (aux_lem_19671 (ι := ι) (l := l))).aux_sym_7447 (of_finset_lem_47 (Finset.mem_singleton_self _))
    rw [aux_sym_2786.aux_sym_6701, aux_sym_876, eq_zero_of_finset_lem_24 aux_lem_20689 (aux_sym_2841.aux_sym_3123 _ aux_lem_19671) h_step_19418 hd, aux_sym_876,
      eq_zero_of_finset_lem_24 aux_lem_20689 hN on hd, add_zero]

open Classical in
private theorem eventually_filter_lem_30 {N : aux_sym_10453 p m} (h : AuxNs3625 N) : ∀ᶠ d in atTop, S.aux_sym_10683 γ lam ι N =
    if N.FG then S.aux_sym_10777 γ ι (N ⊓ low p m d) else S.aux_sym_10777 γ ι (N ⊓ low p m d) ⊞₂ S.finsetDef_187 γ lam ι m d := by
  rcases h with fg | cof
  · obtain ⟨d₀, le⟩ := aux_iff_lem_159.1 fg
    filter_upwards [eventually_ge_atTop d₀] with d hd
    have mono : low p m d₀ ≤ low p m d := Finsupp.supported_mono (Set.Iio_subset_Iio hd)
    rw [ite_eq_left fg, S.aux_eq_lem_9022 fg, inf_eq_left.2 (le.trans mono)]
  · filter_upwards [eventually_forall_ge_atTop.2 cof] with d aux_sym_3399
    rw [ite_eq_right cof.aux_lem_11666, S.aux_eq_lem_11996 ok aux_sym_3399]

theorem aux_sym_2250 : AuxNs5986.matrixDef_274 (fun N : {N : aux_sym_10453 p m // AuxNs3625 N} => S.aux_sym_10683 γ lam ι N.1)
    fun (g : aux_sym_2902 p m) N => ⟨aux_sym_192 g N.1, N.2.aux_sym_192 g⟩ := by
  classical
  intro g σ κ _ _ t a α
  obtain ⟨d, ⟨fix, -⟩, aux_sym_8607⟩ := ((eventually_filter_eq_lem_36 g).and (eventually_all.2 fun i =>
    (S.eventually_filter_lem_30 (ι := ι) ok (a i).2).and (S.eventually_filter_lem_30 (ι := ι) ok ((a i).2.aux_sym_192 g)))).exists
  have move : ∀ N : aux_sym_10453 p m, aux_sym_7793 _ ι g • S.aux_sym_10777 γ ι (N ⊓ low p m d) = S.aux_sym_10777 γ ι (aux_sym_192 g N ⊓ low p m d) := fun N => by
    rw [S.aux_eq_lem_15905 ok.pf (aux_lem_31501 (aux_lem_15755 d) inf_le_right), aux_eq_lem_5771, fix]
  have top : aux_sym_7793 _ ι g • S.aux_sym_10777 γ ι (low p m d) = S.aux_sym_10777 γ ι (low p m d) := by rw [S.aux_eq_lem_15905 ok.pf (aux_lem_15755 d), fix]
  have aux_sym_10934 := fun N : aux_sym_10453 p m => S.aux_lem_19596 (ι := ι) (N := N ⊓ low p m d) ok inf_le_right
  simp only [fun i => (aux_sym_8607 i).1, fun i => (aux_sym_8607 i).2, aux_iff_lem_1092]
  exact AuxNs5986.of_matrix_lem_377 (W.act.hom (aux_sym_7793 _ ι g)) (W.fld_1840 _) (S.aux_lem_12406 ok m d).1 top
    (fun i => move _) (fun i => move _)
    (fun i => ⟨aux_sym_10934 _, aux_sym_10934 _⟩) (fun i => ⟨aux_sym_10934 _, aux_sym_10934 _⟩) _ t α

end aux_sym_10109
end aux_sym_4249.AuxNs4096
