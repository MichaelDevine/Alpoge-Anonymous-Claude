module
public import Proofs.Submodule.SubmodulePrimeFilterDefs2
public import Proofs.Measure.MeasureMatrixZmod16
public import Proofs.Measure.MeasureMatrixLinearMap3
import Proofs.Submodule.SubmodulePrimeEventually2
import Proofs.Submodule.SubmoduleZmodPrime8
import Proofs.Measure.MeasureMatrixSubmodule11

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} [W.IsDense] (S : aux_sym_10109 D)
  {γ : ℝ → ℝ≥0} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : AuxNs149 p γ lam)
namespace aux_sym_10109
include ok

theorem aux_lem_24436 (g : aux_sym_2902 p m) : AuxNs938 {y | Cone (S.aux_sym_10683 γ lam ι '' {N | AuxStruct11 g N}) y} where
  zero := .zero
  smul c _ h := .smul c h
  box _ h _ h' := .box h h'
  add x hx y hy z hz := by
    obtain ⟨d, aux_sym_1480, hx, hy, hz⟩ := ((eventually_filter_lem_23 g).and ((S.eventually_filter_mem_lem_11 ok hx).and
      ((S.eventually_filter_mem_lem_11 ok hy).and (S.eventually_filter_mem_lem_11 ok hz)))).exists
    exact (S.aux_lem_7489 ok aux_sym_1480).add x hx y hy z hz

theorem aux_lem_20461 (g : aux_sym_2902 p m) (y : W.M.F) (h : Cone (S.aux_sym_10683 γ lam ι '' {N | AuxStruct11 g N}) y) :
    AuxNs285 y := by
  obtain ⟨d, aux_sym_1480, hy⟩ := ((eventually_filter_lem_23 g).and (S.eventually_filter_mem_lem_11 ok h)).exists
  exact S.aux_lem_11911 ok aux_sym_1480 hy

theorem aux_lem_18324 (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ o, aux_sym_6440.aux_sym_9799 (S.aux_sym_10683 γ lam ι (aux_decl_292 (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) j)) o ∧
    ∀ N, (∃ j' ≤ j, N = aux_decl_292 (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) j') ∨ AuxNs6004 1 l N →
      aux_sym_6440.AuxNs5301 (S.aux_sym_10683 γ lam ι (aux_decl_292 (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) j)) o (S.aux_sym_10683 γ lam ι N) := by
  have line : ∀ {i}, i ≤ m + 1 → S.aux_sym_10683 γ lam ι (aux_decl_292 (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) i) =
      S.G γ (m + 1) i (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) := fun hi =>
      (S.aux_eq_lem_9022 (aux_lem_21026 _ _)).trans (S.aux_eq_lem_15536 ok.pf aux_lem_29658 hi)
  obtain ⟨o, aux_sym_2786, aux_sym_3123, on, aux_sym_10934⟩ := S.aux_le_lem_3198 ok (ι := ι) l hj
  refine ⟨o, line hj ▸ aux_sym_2786, fun N hN => line hj ▸ ?_⟩
  rcases hN with ⟨j', hj', rfl⟩ | off
  · exact line (hj'.trans hj) ▸ aux_sym_10934 j' hj'
  obtain ⟨d, aux_sym_4525⟩ := S.aux_exists_lem_318 (ι := ι) ok off
  have z := (S.aux_exists_lem_338 (ι := ι) ok (off.imp (·.1) (·.1))).1
  have h_step_19418 := ((S.aux_sym_10068 ok.pf hj).eqv.aux_sym_35 aux_lem_19671).aux_sym_7447 
    (of_finset_lem_47 (Finset.mem_singleton_self (aux_sym_6593 p m ι l)))
  rw [aux_sym_2786.aux_sym_6701, eq_zero_of_finset_lem_24 aux_lem_20689.symm z aux_sym_4525 h_step_19418,
    eq_zero_of_finset_lem_24 aux_lem_20689.symm z aux_sym_4525 on, add_zero]

open Classical in
private theorem eventually_filter_lem_30 {N : aux_sym_10453 p m} (h : AuxNs3625 N) : ∀ᶠ d in atTop, S.aux_sym_10683 γ lam ι N =
    if N.FG then S.aux_sym_10777 γ ι (N ⊓ low p m d) else S.aux_sym_10777 γ ι (N ⊓ low p m d) ⊞₂ S.finsetDef_187 γ lam ι m d := by
  by_cases fg : N.FG
  · obtain ⟨d, hd⟩ := aux_iff_lem_159.1 fg
    filter_upwards [eventually_ge_atTop d] with e he
    rw [ite_eq_left fg, S.aux_eq_lem_9022 fg,
      inf_eq_left (b := low p m e).2 (hd.trans (Finsupp.supported_mono (Set.Iio_subset_Iio he)))]
  · obtain ⟨d, hd⟩ := eventually_atTop.1 (h.resolve_left fg)
    filter_upwards [eventually_ge_atTop d] with e he
    rw [ite_eq_right fg, S.aux_eq_lem_11996 ok fun l hl => hd l (he.trans hl)]

open Classical in
theorem aux_sym_2250 : AuxNs5986.matrixDef_274 (fun N : {N : aux_sym_10453 p m // AuxNs3625 N} => S.aux_sym_10683 γ lam ι N.1)
    fun (g : aux_sym_2902 p m) N => ⟨aux_sym_192 g N.1, N.2.aux_sym_192 g⟩ := by
  intro g _ _ _ _ t a α
  obtain ⟨d, ⟨keep, -⟩, hz⟩ := ((eventually_filter_eq_lem_36 g).and (eventually_all.2 fun i =>
    (S.eventually_filter_lem_30 (ι := ι) ok (a i).2).and (S.eventually_filter_lem_30 (ι := ι) ok ((a i).2.aux_sym_192 g)))).exists
  simp only [fun i => (hz i).1, fun i => (hz i).2, aux_iff_lem_1092]
  have move : ∀ N : aux_sym_10453 p m, aux_sym_3844.aux_decl_926 (W.act.hom (aux_sym_7793 _ ι g)) (W.fld_1840 _ Unit)
      (S.aux_sym_10777 γ ι (N ⊓ low p m d)) = S.aux_sym_10777 γ ι (aux_sym_192 g N ⊓ low p m d) := fun N => by
    rw [← AuxStruct53.aux_sym_192, ← W.aux_eq_lem_22, S.aux_eq_lem_15905 ok.pf (aux_lem_31501 (aux_lem_15755 d) inf_le_right), aux_eq_lem_5771,
      keep]
  exact AuxNs5986.of_matrix_lem_377 _ (W.fld_1840 _) (S.aux_lem_12406 ok m d).1
    (by simpa [keep] using move (low p m d)) (fun _ => move _) (fun _ => move _)
    (fun _ => ⟨S.aux_lem_19596 ok inf_le_right, S.aux_lem_19596 ok inf_le_right⟩)
    (fun _ => ⟨S.aux_lem_19596 ok inf_le_right, S.aux_lem_19596 ok inf_le_right⟩) _ t α

end aux_sym_10109
end aux_sym_4249.AuxNs4096
