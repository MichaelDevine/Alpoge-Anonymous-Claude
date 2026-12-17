module
public import Proofs.Measure.MeasureTendstoNhdsDefs2
import Proofs.Measure.MeasureMatrixTendstoEq9
import Proofs.Topology.TendstoEventuallyNhdsEq4

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 aux_sym_3844

namespace AuxNs6375
variable {m : AuxNs6375 aux_sym_247} {J : auxDef_6965 aux_sym_247} {Δ : ℕ → auxDef_6965 aux_sym_247} (aux_sym_5952 : m.AuxNs424 J) (h : AuxNs6188 aux_sym_1917.AuxNs392 J Δ)
  {M : aux_sym_3844.{0} ℚ} {F : aux_sym_1917 aux_sym_247 → M.F} (r : aux_sym_96 aux_sym_1917.AuxNs392 J M F)
include aux_sym_5952 h r

theorem AuxNs424.eq_of_finset_lem_142 {I I' : Finset aux_sym_247} (hd : Disjoint I I') (hI : I.Nonempty) (hI' : I'.Nonempty)
    {ι κ : Type} [Fintype ι] [Fintype κ] {S : M.Sub ι} {T : M.Sub κ} (hS : AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 F I) ι S)
    (hT : AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 F I') κ T) : aux_sym_6360 (M := M) (S.aux_decl_828 T) = aux_sym_6360 S * aux_sym_6360 T := by
  have B : ∀ n : ℕ, MatrixNnrealCardStruct (m.aux_sym_4681 I) (m.aux_sym_4681 I') (m.top I) (m.top I') n (1 / (n + 1)) := fun n =>
    Classical.choice <| nonempty_of_nnreal_lem_3 m.mass (m.prod.aux_lem_150 hd) (AuxStruct26.aux_lem_6871 _) (AuxStruct26.aux_lem_6871 _)
      (m.of_finset_lem_303 I) (m.of_finset_lem_303 I') (m.eq_zero_of_finset_lem_16 I) (m.eq_zero_of_finset_lem_16 I') (m.aux_eq_zero_lem_1865 hI) (m.aux_eq_zero_lem_1865 hI') n
      (by positivity)
  refine eq_of_tendsto_eventually_lem_2 (l := atTop) (p := fun a => a.1.1.AuxNs6217 I) (p' := fun a => a.1.1.AuxNs6217 I')
    (fun w => r.tendsto_nhds_lem_47 aux_sym_10855 h atTop (fun x => x.AuxNs6217 I ∨ x.AuxNs6217 I')
      (fun x hx => hx.elim (fun hx => ⟨I, hx⟩) (fun hx => ⟨I', hx⟩)) (.inl aux_sym_1917.aux_lem_14245)
      (fun n => (B n).N) (fun n => (B n).mass) (fun n => approx (B n)) (fun n => aux_lem_28580 (B n))
      (fun s hs => aux_sym_5952.tendsto_nhds_lem hd B s hs) w)
    (fun n => (B n).closed) (fun n => (B n).closed') (fun n => (B n).indep) ?_ ?_ ?_ ?_
  · rintro ⟨⟨x, -⟩, b⟩ (hx : x.AuxNs6217 I)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hx.eventually_filter_lem_13] with n hn
    exact aux_lem_32352 (B n) hx (by simpa using hn) b
  · rintro ⟨⟨x, -⟩, b⟩ (hx : x.AuxNs6217 I')
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hx.eventually_filter_lem_13] with n hn
    exact aux_lem_8567 (B n) hd hx (by simpa using hn) b
  · refine AuxStruct26.AuxNs457.mono ?_ hS
    rintro _ ⟨x, b, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inl hx⟩, b), hx⟩, rfl⟩
  · refine AuxStruct26.AuxNs457.mono ?_ hT
    rintro _ ⟨x, b, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inr hx⟩, b), hx⟩, rfl⟩

theorem AuxNs424.aux_lem_30262 : AuxNs2568 aux_sym_1917.AuxNs392 F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨a, ha⟩ : ∃ a : aux_sym_247, a ∉ I ∪ I' := Infinite.exists_notMem_finset (α := ℕ × ℕ) _
  obtain ⟨b, hb⟩ : ∃ b : aux_sym_247, b ∉ insert a (I ∪ I') := Infinite.exists_notMem_finset (α := ℕ × ℕ) _
  have up : ∀ {K : Finset aux_sym_247} (c : aux_sym_247) {μ : Type} [Fintype μ] {X : M.Sub μ},
      AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 F K) μ X → AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 F (insert c K)) μ X :=
    fun c => AuxStruct26.AuxNs457.mono <| by
      rintro _ ⟨x, t, hx, hK, rfl⟩
      exact .gen ⟨x, t, hx, hK.aux_lem_256 (Finset.subset_insert c _), rfl⟩
  refine AuxNs424.eq_of_finset_lem_142 aux_sym_5952 h r ?_ (Finset.insert_nonempty a I) (Finset.insert_nonempty b I')
    (up a hS) (up b hT)
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at ha hb
  rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.mem_insert, not_or]
  exact ⟨⟨Ne.symm hb.1, ha.2⟩, hb.2.1, hd⟩

end AuxNs6375
end aux_sym_4249
