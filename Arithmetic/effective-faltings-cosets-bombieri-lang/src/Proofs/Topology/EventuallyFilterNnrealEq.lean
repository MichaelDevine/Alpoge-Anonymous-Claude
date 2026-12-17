module

public import Proofs.Measure.MeasureTendstoNhdsDefs2
import Proofs.Measure.MeasureMatrixTendstoEq4
import Proofs.Topology.TendstoEventuallyNhdsEq2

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
    (nonempty_of_nnreal_lem_3 m.mass (m.prod.aux_lem_150 hd) (AuxStruct26.aux_lem_6871 _) (AuxStruct26.aux_lem_6871 _) (m.of_finset_lem_303 I)
      (m.of_finset_lem_303 I') (m.eq_zero_of_finset_lem_16 I) (m.eq_zero_of_finset_lem_16 I') (m.aux_eq_zero_lem_1865 hI) (m.aux_eq_zero_lem_1865 hI') n (by positivity)).some
  let Q : aux_sym_1917 aux_sym_247 → Prop := fun x => x.AuxNs6217 I ∨ x.AuxNs6217 I'
  have chain : ∀ {x : aux_sym_1917 aux_sym_247} {I₀}, x.AuxNs6217 I₀ → ∀ᶠ n : ℕ in atTop, (x.lift (n : ℝ≥0) I₀).AuxNs423 :=
    fun hx => tendsto_natCast_atTop_atTop.eventually hx.eventually_filter_lem_13
  refine eq_of_tendsto_eventually_lem_2 (l := atTop) (U := fun n => auxDef_9356 Q (approx (B n))) (V := auxDef_9356 Q F)
    (r.tendsto_nhds_lem_47 aux_sym_10855 h atTop Q (fun x hx => hx.elim (⟨I, ·⟩) (⟨I', ·⟩)) (.inl aux_sym_1917.aux_lem_14245)
      (fun n => (B n).N) (fun n => (B n).mass) (fun n => approx (B n)) (fun n => aux_lem_28580 (B n))
      (aux_sym_5952.tendsto_nhds_lem hd B))
    (fun n => (B n).closed) (fun n => (B n).closed') (fun n => (B n).indep)
    (p := fun a => a.1.1.AuxNs6217 I) (p' := fun a => a.1.1.AuxNs6217 I')
    (fun a ha => (chain ha).mono fun n hn => aux_lem_32352 (B n) ha hn a.2)
    (fun a ha => (chain ha).mono fun n hn => aux_lem_8567 (B n) hd ha hn a.2) (hS.mono ?_) (hT.mono ?_)
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inl hx⟩, a), hx⟩, rfl⟩
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inr hx⟩, a), hx⟩, rfl⟩

theorem AuxNs424.aux_lem_30262 : AuxNs2568 aux_sym_1917.AuxNs392 F := by
  intro I I' hd ι κ _ _ S T hS hT
  have : Infinite aux_sym_247 := inferInstanceAs (Infinite (ℕ × ℕ))
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (I ∪ I')
  obtain ⟨n', hn'⟩ := Infinite.exists_notMem_finset (insert n (I ∪ I'))
  have aux_sym_6938 : ∀ (I : Finset aux_sym_247) (n : aux_sym_247), ∀ U ∈ finsetDef_67 aux_sym_1917.AuxNs392 F I,
      AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 F (insert n I)) Unit U := by
    rintro I n _ ⟨x, a, hx, hI, rfl⟩
    exact .gen ⟨x, a, hx, hI.aux_lem_256 (Finset.subset_insert n I), rfl⟩
  refine aux_sym_5952.eq_of_finset_lem_142 h r ?_ (Finset.insert_nonempty n I) (Finset.insert_nonempty n' I')
    (hS.mono (aux_sym_6938 I n)) (hT.mono (aux_sym_6938 I' n'))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hn hn'
  simp [hd, hn.2, hn'.1, hn'.2.1]

end AuxNs6375
end aux_sym_4249
