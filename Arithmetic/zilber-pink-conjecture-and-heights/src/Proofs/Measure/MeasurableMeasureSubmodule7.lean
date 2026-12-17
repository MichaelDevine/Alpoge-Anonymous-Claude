module

public import Proofs.Measure.MeasurableMeasureSubmodule8
import Proofs.Measure.MeasurableMeasureComplexLe2
import Proofs.Submodule.SubmoduleZmodPrime11
import Proofs.ZMod.ZmodPrimeNnreal44
import Proofs.Measure.MeasureFilterEnnrealEq10
import Proofs.Measure.MeasurableMeasureIntegrableLe61

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs1028.AuxNs5297 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)}

private theorem of_measurable_lem_44 {Ω L : Type} [MeasurableSpace Ω] [aux_sym_7861 L] (C : AuxNs3234 Ω L)
    {x x' : aux_sym_6440 L} (o : aux_sym_6440.aux_sym_9799 x x') (h : ∀ F, MeasurableSet F → aux_sym_6440.AuxNs6352 x x' (C.cell F))
    (c : ℝ) : C.AuxNs6352 (x.step c) := by
  have k : ∀ f : Lp ℝ 2 C.ν, aux_sym_6129 x (C.aux_sym_5807 f) + aux_sym_6129 x' (C.aux_sym_5807 f) = 0 := fun f => by
    rw [aux_sym_876 x, aux_sym_876 x']
    exact (o.aux_sym_6701 _).1 fun a =>
      h _ ((Lp.aestronglyMeasurable f).measurable_mk measurableSet_Ici)
  refine (C.aux_iff_lem_110 _).2 fun f => ((C.aux_lem_32421 f).aux_sym_6701 x).2 ?_ c
  linarith [k f, k (-f), (C.aux_lem_32421 f).aux_le_lem_6218 x, (C.aux_lem_32421 f).aux_le_lem_6218 x']
namespace AuxStruct249
open AuxNs837
variable (d : AuxStruct249 ζ κ j E)

private theorem aux_eq_lem_520 (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).ζ (aux_decl_292 (aux_sym_253 0) i)) = ζ E (aux_sym_2275 n (β, false) i) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [aux_eq_zero_lem_287, aux_eq_zero_lem_1105 h d.aux_sym_4795, aux_decl_292, Nat.sub_zero, ← Nat.cast_pow, ZMod.natCast_self, zero_smul,
      Submodule.span_zero_singleton, (d.b.X β).aux_sym_8186.bot]
    exact aux_sym_3844.aux_eq_zero_lem_1355 _ _
  · have := d.b.zmod_fld_4 β 0 ⟨i, (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)⟩
      (Nat.le_of_succ_le_succ hi)
    simp only [aux_sym_27, ZMod.val_zero, Nat.cast_zero, zero_smul, add_zero] at this
    exact this.trans (aux_eq_lem_10302 h d.aux_sym_4795 (β, false) ⟨i, _⟩).symm
private theorem aux_eq_lem_16003 (β : σ) {i : ℕ} (hi : i ≤ j β) :
    aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).ζ (aux_decl_292 (aux_sym_253 1) (i + 1))) = ζ E (aux_sym_2275 n (β, true) (i + 1)) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  exact (d.b.aux_sym_10197 β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans
    (aux_eq_lem_10302 h d.aux_sym_4795 (β, true) ⟨i, _⟩).symm
private theorem eq_of_zmod_lem_57 (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.aux_decl_299 β z).up = aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).ζ (aux_decl_292 (aux_sym_253 0 + z • aux_sym_253 1) (j β + 1))) :=
  congrArg (aux_sym_2222 (d.b.aux_sym_6360 β)) ((d.b.X β).aux_eq_lem_12524 z)
private theorem aux_eq_lem_11757 (β : σ) :
    (d.aux_decl_299 β 0).up = aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).ζ (aux_decl_292 (aux_sym_253 0) (j β + 1))) := by
  rw [eq_of_zmod_lem_57, zero_smul, add_zero]
private def aux_sym_326 : σ × Bool → AuxNs5727 W.M
  | (β, false) => d.aux_decl_299 β 0
  | (β, true) => d.aux_decl_272 β

private def aux_sym_2554 : AuxNs3234 (σ × Bool → ℝ) (W.M.Sub Unit) := d.C.aux_sym_254 (flat σ) (flat σ).measurable

private theorem aux_sym_7249 : ∃ f : σ × Bool → Lp ℝ 2 d.aux_sym_2554.ν,
    (∀ q, f q =ᵐ[d.aux_sym_2554.ν] fun x => x q) ∧ ∀ q, d.aux_sym_2554.aux_sym_5807 (f q) = ζ E (aux_sym_2275 n q (j q.1 + 1)) := by
  have cells : ∀ q a, d.aux_sym_2554.cell {x | a ≤ x q} = (ζ E (aux_sym_2275 n q (j q.1 + 1))).step a := by
    rintro ⟨β, _ | _⟩ a
    · rw [← d.aux_eq_lem_520 β le_rfl, ← d.aux_eq_lem_11757]
      exact d.aux_lem_23672.fld_1700 β a
    · rw [← d.aux_eq_lem_16003 β le_rfl]
      exact d.aux_lem_23672.fld_1129 β a
  have mem : ∀ q, MemLp (fun x : σ × Bool → ℝ => x q) 2 d.aux_sym_2554.ν := fun q =>
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply q).aemeasurable).1
      ((aux_sym_6440.aux_eq_lem_9475 _ fun a =>
        (map_measureReal_apply (measurable_pi_apply q) measurableSet_Ici).trans
        ((d.aux_sym_2554.measurable_fld_7 _ (measurable_pi_apply q measurableSet_Ici)).symm.trans
          (congrArg val (cells q a)))) ▸ aux_sym_6440.aux_lem_10232 _)
  exact ⟨fun q => (mem q).toLp _, fun q => (mem q).coeFn_toLp, fun q => aux_sym_6440.ext (funext fun a =>
    (d.aux_sym_2554.aux_le_lem_9408 _ (measurable_pi_apply q) (mem q).coeFn_toLp a).trans (cells q a))⟩
include d in
private theorem finset_of_nnreal_lem_6 (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    AuxNs285 (b • ζ E w ⊞₂ aux_sym_4518 Finset.univ fun q => a q • ζ E (aux_sym_2275 n q (j q.1 + 1))) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  simpa [h.add _ _ _ d.aux_sym_4795, h.smul _ _ _ d.aux_sym_4795, sum_eq_of_nnreal_finset_lem_7 h d.aux_sym_4795] using
    d.ex.normal E (b • w + ∑ q, a q • aux_sym_2275 n q (j q.1 + 1)) d.aux_sym_4795
include d in
private theorem aux_eq_lem_5155 (q q' : σ × Bool) :
    aux_sym_6129 (ζ E (aux_sym_2275 n q (j q.1 + 1))) (ζ E (aux_sym_2275 n q' (j q'.1 + 1))) =
    if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  rw [aux_eq_lem_7859 h d.aux_sym_4795 q q' (d.lt q.1) (d.lt q'.1)]
  split_ifs with e <;> simp [e]
private theorem measure_eq_lem_18 :
    d.aux_sym_2554.ν = Measure.pi fun q => gaussianReal 0 ((j q.1 + 1) * κ).toNNReal := by
  obtain ⟨f, hf, hx⟩ := d.aux_sym_7249
  rw [measure_eq_of_nnreal_finset_lem d.aux_sym_2554 hf hx (fun a => by simpa using d.finset_of_nnreal_lem_6 0 a 0)
    fun q q' e => by rw [d.aux_eq_lem_5155, if_neg e]]
  simp only [← aux_sym_2604, d.aux_eq_lem_5155, if_true]
theorem aux_decl_3 : d.C.ν = aux_sym_8265 j κ := by
  rw [← (flat σ).map_symm_map (μ := aux_sym_8265 j κ), measure_eq_lem_17, ← d.measure_eq_lem_18]
  exact (flat σ).map_symm_map.symm
theorem aux_sym_4770 (β : σ) (c : ℝ) (F : Set (σ → ℝ)) (hF : MeasurableSet F) :
    (aux_sym_7006 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c =
      (aux_sym_7006 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (aux_sym_4028 ⁻¹' F) ⊔
        (aux_sym_7006 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (aux_sym_4028 ⁻¹' F)ᶜ := by
  rw [d.aux_eq_lem_10583]
  exact of_measurable_lem_44 (d.C.aux_sym_254 aux_sym_4028 measurable_lem_27) (d.aux_decl_299 β _).aux_sym_2786
    (fun _ => d.of_measurable_zmod_lem_9 β _) c F hF
def auxDef_114 (β : σ) : W.M.F :=
  aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).ζ (aux_decl_292 (aux_sym_253 0) (j β)) ⊞₂ (d.b.X β).ζ (aux_decl_292 (aux_sym_253 1) 1))
private theorem aux_eq_lem_7644 (β : σ) : d.auxDef_114 β = aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).ζ (auxDef_929 p (j β))) := by
  rw [auxDef_114, aux_eq_lem_13586 (d.b.X β).aux_sym_8186.toAuxStruct90]
theorem aux_sym_2765 (β : σ) : (d.aux_decl_299 β 0).up ⊞₂ (d.aux_decl_299 β (p ^ j β)).up = d.auxDef_114 β ⊞₂ (d.aux_decl_299 β 0).up := by
  rw [aux_eq_lem_11757, eq_of_zmod_lem_57, aux_eq_lem_7644, ← aux_sym_3844.aux_sym_1736, ← aux_sym_3844.aux_sym_1736, zmod_lem_103 (d.b.X β).aux_sym_8186.toAuxStruct90]
private theorem aux_lem_12621 (β β' : σ) {l : ℕ} (hl : l = 0 ∨ l = 1) :
    aux_sym_6440.AuxNs5301 (aux_sym_2222 (d.b.aux_sym_6360 β') ((d.b.X β').ζ (aux_decl_292 (aux_sym_253 l) (j β' + 1))))
      (aux_sym_2222 (d.b.aux_sym_6360 β') ((d.b.X β').ζ (hyp 1 l))) (d.auxDef_114 β) := by
  have aux_sym_8186 := (d.b.X β').aux_sym_8186.toAuxStruct90
  have o : aux_sym_6440.aux_sym_9799 ((d.b.X β').ζ (aux_decl_292 (aux_sym_253 l) (j β' + 1))) ((d.b.X β').ζ (hyp 1 l)) :=
    aux_eq_lem_2083 (p := p) (aux_sym_253 l) ▸ (aux_sym_8186.aux_lem_5288 1).aux_sym_2786 l
  rw [aux_eq_lem_7644]
  rcases eq_or_ne β β' with rfl | ne
  · exact aux_sym_3844.aux_lem_13510 _ _ o (aux_lem_8960 aux_sym_8186 hl)
  · refine ((aux_sym_3844.aux_lem_8935 _ _ o).aux_sym_6701 _).2 ?_
    rw [d.b.aux_sym_8686 β β' _ _ ne (.inl aux_lem_33233) (.inl (aux_lem_21026 _ _)),
      d.b.aux_sym_8686 β β' _ _ ne (.inl aux_lem_33233) (.inr (aux_lem_33376 _ _)), add_zero]
theorem aux_lem_19563 (β : σ) (a : ℝ) : d.C.AuxNs6352 ((d.auxDef_114 β).step a) :=
  d.aux_lem_23672.aux_sym_10934 _ fun β' =>
    ⟨by rw [AuxNs5727.AuxNs6352, aux_eq_lem_11757]; exact d.aux_lem_12621 β β' (.inl rfl) a,
      d.aux_lem_12621 β β' (.inr rfl) a⟩
private def nnrealDef_196 (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  aux_sym_2275 n (β, false) (j β) + aux_sym_2275 n (β, true) 1 + aux_sym_2275 n (β, false) (j β + 1)

private theorem aux_sym_4110 (β : σ) : d.auxDef_114 β ⊞₂ (d.aux_decl_299 β 0).up = ζ E (nnrealDef_196 n j β) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  rw [nnrealDef_196, h.add _ _ _ d.aux_sym_4795, h.add _ _ _ d.aux_sym_4795, ← d.aux_eq_lem_520 β (Nat.le_succ _),
    ← d.aux_eq_lem_520 β le_rfl, ← d.aux_eq_lem_16003 β (Nat.zero_le _), auxDef_114, d.aux_eq_lem_11757]
  exact congrArg (· ⊞₂ _) (aux_sym_3844.aux_sym_1736 _ _ _ _)
private theorem aux_lem_29127 (β : σ) (a : ℝ) : d.aux_sym_2554.AuxNs6352 ((ζ E (nnrealDef_196 n j β)).step a) :=
    fun F hF => by
  refine ((d.C.aux_iff_lem_110 _).2 fun f => ?_) _ ((flat σ).measurable hF)
  rw [← d.aux_sym_4110]
  refine (d.C.aux_lem_32421 f).aux_lem_29127 (fun b => (d.C.aux_iff_lem_110 _).1 (d.aux_lem_19563 β b) f)
    (fun b => ?_) a
  rw [← d.aux_lem_23672.fld_1700]
  exact (d.C.aux_iff_lem_110 _).1
    (d.C.of_measurable_lem_43 (measurableSet_le measurable_const (by fun_prop))) f
private def aux_sym_4096 (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem sum_eq_lem_535 (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, aux_sym_4096 j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp [aux_sym_4096, add_mul, Finset.sum_add_distrib, Pi.single_apply]
  field_simp
  ring
include d in
private theorem aux_eq_lem_5712 (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) :
    aux_sym_6129 (ζ E (aux_sym_2275 n q i)) (ζ E (nnrealDef_196 n j β)) = (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) +
      (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
      if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  have := d.lt β
  rw [nnrealDef_196, eq_of_nnreal_lem_14 h d.aux_sym_4795, eq_of_nnreal_lem_14 h d.aux_sym_4795, aux_eq_lem_7859 h d.aux_sym_4795 _ _ hi this.le,
    aux_eq_lem_7859 h d.aux_sym_4795 _ _ hi (by omega), aux_eq_lem_7859 h d.aux_sym_4795 _ _ hi this]
include d in
private theorem aux_eq_lem_12256 (β : σ) (q : σ × Bool) :
    aux_sym_6129 (ζ E (aux_sym_2275 n q (j q.1 + 1))) (ζ E (nnrealDef_196 n j β)) = aux_sym_4096 j β q * ((j q.1 + 1) * κ) := by
  rw [d.aux_eq_lem_5712 β q (d.lt q.1)]
  rcases q with ⟨β', _ | _⟩ <;> by_cases e : β' = β
  all_goals first | (subst e; simp [aux_sym_4096] <;> field_simp <;> ring) | simp [aux_sym_4096, e, Pi.single_apply]
include d in
private theorem aux_eq_lem_6438 (β : σ) : aux_sym_2804 (ζ E (nnrealDef_196 n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  have := d.lt β
  rw [← aux_sym_2604]
  nth_rw 2 [nnrealDef_196]
  rw [eq_of_nnreal_lem_14 h d.aux_sym_4795, eq_of_nnreal_lem_14 h d.aux_sym_4795, aux_sym_876, d.aux_eq_lem_5712 β _ this.le, aux_sym_876,
    d.aux_eq_lem_5712 β _ (by omega), aux_sym_876, d.aux_eq_lem_5712 β _ this]
  simp
  ring
private theorem sum_eq_lem_215 (β : σ) :
    ∑ q, aux_sym_4096 j β q ^ 2 * ((j q.1 + 1) * κ) = (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  rw [Fintype.sum_eq_add (β, false) (β, true) (by simp) fun q hq => by
    simp [aux_sym_4096, Pi.single_apply, hq.1, hq.2]]
  simp [aux_sym_4096]
  field_simp
  ring
theorem aux_decl_243 (β : σ) (A : Set (AuxNs34 σ)) (a a' s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') :
    aux_sym_6360 (d.C.cell A ⊓ (aux_sym_7006 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step a') ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  have hκ := d.ex.pos
  have hj : (j β : ℝ) / (j β + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  obtain ⟨f, hf, hx⟩ := d.aux_sym_7249
  obtain ⟨μ, _, fst, h_step_14772, law⟩ := measurable_measure_eq_of_nnreal_lem d.aux_sym_2554 hf hx (d.aux_lem_29127 β) (d.finset_of_nnreal_lem_6 _)
  have hA' := (flat σ).symm.measurable hA
  have pre : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have key := exp_le_of_measurable_measure_lem μ (v := fun q => (j q.1 + 1) * κ) (r := aux_sym_4096 j β)
    (N := (4 * j β + 2) * κ) (w := 2 * κ) (fun q => by positivity)
    (by rw [sum_eq_lem_215]; exact sub_le_self _ (by positivity)) (by positivity)
    (by rw [sum_eq_lem_215]; nlinarith [mul_le_mul_of_nonneg_left hj hκ.le]) (fun c b => by
      rw [law, d.aux_eq_lem_6438]
      congr 2
      simp [d.aux_eq_lem_5155, d.aux_eq_lem_12256, mul_ite, _root_.sq]) hA' hs (a := a + a')
    fun q hq => by rw [sum_eq_lem_535]; exact (h _ hq).2
  rw [← aux_sym_3844.aux_eq_lem_4150]
  refine le_trans (aux_sym_6440.aux_sym_5520 (le_inf (inf_le_left.trans (congrArg d.C.cell pre).ge) ?_))
    ((h_step_14772 _ _ hA').symm.le.trans (key.trans_eq ?_))
  · rw [d.aux_eq_lem_10583, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast, ← d.aux_sym_4110, ← d.aux_sym_2765]
    refine le_trans (inf_le_inf_right _ ?_) (aux_sym_6440.aux_le_lem_6193 _ _ a a')
    rw [← d.aux_lem_23672.fld_1700]
    exact d.C.aux_le_lem_9417 hA (measurableSet_le measurable_const (by fun_prop))
      (ae_of_all _ fun ω hω => (h ω hω).1)
  · rw [fst, show 2 * (2 * κ) = 4 * κ by ring]
    exact congrArg _ ((map_measureReal_apply (flat σ).measurable hA').trans (congrArg _ pre))
def aux_sym_3431 : AuxStruct92 p W.M j κ where
  C := d.C
  law := d.aux_decl_3
  Y z s t := (aux_sym_7006 ζ j E z s t).step
  aux_sym_6181 := d.le_of_nnreal_lem_172
  fix z _ _ c h := congrArg (fun x : W.M.F => x.step c) (d.aux_sym_35 z h)
  move := d.move
  aux_sym_4770 := d.aux_sym_4770
  meet := d.aux_decl_243
end AuxStruct249

end aux_sym_4249.AuxNs4096.AuxNs5507
