module

public import Proofs.Measure.MeasurePolyMatrixDefs8
public import Proofs.Measure.MeasurePolyMatrixDefs9
import Proofs.Matrix.MatrixMod28
import Proofs.Topology.FilterFinsetCardLe3
import Proofs.Matrix.MatrixISup
import Proofs.Matrix.MatrixEq9

@[expose] public section

noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033 Matrix
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K}

omit [Infinite K] in
theorem AuxStruct330.aux_lem_6381 (S : AuxStruct330 M) : ∃ S' : AuxNs2888 M, S'.toAuxStruct330 = S := by
  obtain ⟨ρ, hu, aux_sym_6589, hd⟩ := S.aux_lem_93
  exact ⟨⟨S, ρ, fun α => congrArg Units.val (hu α), fun β => congrArg Units.val (aux_sym_6589 β),
    fun t => congrArg Units.val (hd t)⟩, rfl⟩

theorem AuxStruct330.aux_lem_7111 (S : AuxStruct330 M) {ε : ℝ} (hε : 0 < ε) : ∃ (O : M.Sub Unit) (n : ℕ),
    S.AuxNs99 O ∧ aux_sym_3844.aux_sym_6360 O ≤ ε ∧ S.toAuxStruct56.aux_decl_218 n ≤ O ∧ S.toAuxStruct56.aux_sym_117 (-n) ≤ O := by
  obtain ⟨N, hN⟩ := S.aux_le_lem_1450 hε
  exact ⟨S.aux_decl_195 N, N, S.aux_lem_25224 N, hN, S.aux_le_lem_1293 N, S.aux_le_lem_3875 N⟩

namespace AuxNs2888
variable (S : AuxNs2888 M)
omit [Infinite K]

private theorem aux_eq_lem_12687 (α : K) : S.ρ (auxDef_1167 α) = S.aux_sym_10153 α := Units.ext (S.aux_sym_8972 α)
private theorem aux_eq_lem_6700 (β : K) : S.ρ (auxDef_6312 β) = S.aux_sym_4028 β := Units.ext (S.aux_sym_6488 β)
private theorem aux_eq_lem_11538 {u : M.toAuxStruct26.subalgebraDef_25ˣ} (h : u • S.toAuxStruct56.w₀ = S.toAuxStruct56.w₀) :
    aux_decl_795 u S.toAuxStruct56.aux_decl_88 = S.toAuxStruct56.aux_decl_88 := aux_eq_lem_9383 fun a => (congrFun h ⌈a - 1 / 2⌉).le

theorem aux_lem_26669 {T : M.Sub Unit} (h : S.AuxNs99 T) (g : SpecialLinearGroup (Fin 2) K) :
    Stab (S.ρ g).1 T := by
  refine (Subgroup.closure_induction (p := fun x _ => Stab (S.ρ x).1 T ∧ Stab (S.ρ x⁻¹).1 T)
    ?_ (by simp [Stab.aux_sym_62]) (fun x y _ _ hx hy => ?_) (fun x _ hx => ?_)
    (subgroup_eq_of_local_ring_lem (A := K) ▸ Subgroup.mem_top g)).1
  · rintro _ (⟨α, rfl⟩ | ⟨α, rfl⟩) <;>
      simp only [map_inv, aux_eq_lem_12687, aux_eq_lem_6700, AuxStruct330.aux_sym_10153, AuxStruct330.aux_sym_4028, ← AuxNs3771.aux_eq_lem_7670]
    exacts [⟨h.aux_lem_17413 α, h.aux_lem_17413 (-α)⟩, ⟨h.aux_lem_6788 α, h.aux_lem_6788 (-α)⟩]
  · simpa only [_root_.mul_inv_rev, map_mul] using ⟨hx.1.mul hy.1, hy.2.mul hx.2⟩
  · simpa only [inv_inv] using hx.symm

theorem aux_eq_lem_3808 : S.aux_sym_1808 (0 : K) = S.toAuxStruct56.aux_decl_88 :=
  (congrArg (aux_decl_795 · _) (S.aux_eq_lem_12687 0)).trans (S.aux_eq_lem_11538 (S.aux_eq_lem_12613 _))

theorem aux_eq_lem_10382 : S.aux_sym_1808 OnePoint.infty = S.toAuxStruct56.w' := aux_sym_6440.ext (funext fun a => by
  rw [aux_sym_1808, aux_eq_lem_7525, aux_eq_lem_353]
  simp only [aux_sym_4088, map_mul, aux_eq_lem_12687, aux_eq_lem_6700]
  exact congrFun (S.aux_eq_lem_13062 one_ne_zero) _)

theorem aux_eq_lem_15108 (a : ℝ) : (S.aux_sym_1808 (1 : K)).step a = (S.toAuxStruct56.aux_decl_218 ⌈a - 1 / 2⌉).linearMapDef_4 (S.u 1) := by
  rw [aux_sym_1808, aux_eq_lem_7525]; exact congrArg (AuxStruct26.Sub.linearMapDef_4 · _) (S.aux_sym_8972 1)

theorem aux_eq_lem_5287 (g : SpecialLinearGroup (Fin 2) K) :
    aux_decl_795 (S.ρ g) S.toAuxStruct56.aux_decl_88 = S.aux_sym_1808 (aux_sym_177 (g 0 0) (g 1 0)) := by
  obtain ⟨t, β, hb⟩ := aux_eq_lem_11508 _ (aux_eq_zero_lem_439 g)
  have hd : S.ρ (auxDef_11672 t) = S.toAuxStruct56.tor (fun i => -2 * i - 1) t := Units.ext (S.fld_561 t)
  conv_lhs => rw [← mul_inv_cancel_left (auxDef_7944 (aux_sym_177 (g 0 0) (g 1 0))) g, map_mul, aux_eq_lem_9250]
  rw [S.aux_eq_lem_11538 (by rw [hb, map_mul, mul_smul, aux_eq_lem_6700, S.aux_eq_lem_16011, hd, AuxStruct56.aux_eq_lem_15210]), aux_sym_1808]

private theorem aux_lem_5438 {s s' : OnePoint K} (h : s ≠ s') : ∃ g : SpecialLinearGroup (Fin 2) K,
    S.aux_sym_1808 s = aux_decl_795 (S.ρ g) S.toAuxStruct56.aux_decl_88 ∧ S.aux_sym_1808 s' = aux_decl_795 (S.ρ g) S.toAuxStruct56.w' := by
  obtain ⟨g, hs, hs'⟩ := aux_eq_lem_7902 h
  refine ⟨g, by rw [aux_eq_lem_5287, hs], ?_⟩
  let g' : SpecialLinearGroup (Fin 2) K := g * auxDef_7944 OnePoint.infty
  have e : aux_sym_177 (g' 0 0) (g' 1 0) = s' := by
    rw [← hs']; congr 1 <;> simp [g', aux_eq_lem_6199, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← e, ← aux_eq_lem_5287, map_mul, aux_eq_lem_9250]; exact congrArg _ S.aux_eq_lem_10382

theorem aux_lem_28589 {s s' : OnePoint K} (h : s ≠ s') : aux_sym_6440.aux_sym_9799 (S.aux_sym_1808 s) (S.aux_sym_1808 s') := by
  obtain ⟨g, hs, hs'⟩ := S.aux_lem_5438 h
  rw [hs, hs']; exact aux_lem_22052 _ S.toAuxStruct56.aux_lem_14833

theorem aux_lem_13534 {T : M.Sub Unit} (hT : S.AuxNs99 T) {s s' : OnePoint K} (h : s ≠ s') :
    aux_sym_6440.AuxNs6352 (S.aux_sym_1808 s) (S.aux_sym_1808 s') T := by
  obtain ⟨g, hs, hs'⟩ := S.aux_lem_5438 h
  rw [hs, hs']; exact aux_lem_23458 (S.aux_lem_26669 hT g) ((S.toAuxStruct56.aux_iff_lem_110 T).2 hT.1)

theorem aux_lem_10713 {O : M.Sub Unit} (hO : S.AuxNs99 O) {n : ℕ} (h₁ : S.toAuxStruct56.aux_decl_218 n ≤ O)
    (h₂ : S.toAuxStruct56.aux_sym_117 (-n) ≤ O) :
    ∃ S' : AuxNs2888 (aux_sym_273 ⊤ O le_top), S'.toAuxStruct56.AuxNs1071 n ∧ (∀ s, S'.aux_sym_1808 s = aux_decl_647 ⊤ O le_top (S.aux_sym_1808 s)) ∧
      ∀ T, S.AuxNs99 T → S'.AuxNs99 (aux_sym_81 ⊤ O le_top Unit T) :=
  ⟨S.aux_decl_310 hO (S.aux_lem_26669 hO), S.toAuxStruct56.aux_lem_8652 hO.1 h₁ h₂, S.aux_eq_lem_4856 hO (S.aux_lem_26669 hO),
    fun _ hT => AuxStruct330.AuxNs99.aux_decl_310 hO hT⟩

end AuxNs2888
end aux_sym_4249.aux_sym_1256
