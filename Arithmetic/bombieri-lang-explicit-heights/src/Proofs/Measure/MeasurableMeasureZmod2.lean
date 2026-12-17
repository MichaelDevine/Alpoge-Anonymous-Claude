module

public import Proofs.Measure.MeasurableMeasureSubmodule3
import Proofs.Measure.MeasurableMeasureComplexLe
import Proofs.Submodule.SubmoduleZmodPrime
import Proofs.ZMod.ZmodPrimeNnreal7
import Proofs.Measure.MeasureFilterEnnrealEq5
import Proofs.Measure.MeasureIntegrableIntegralLe20

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs1028.AuxNs5297 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)}

private theorem of_measurable_lem_44 {Ω L : Type} [MeasurableSpace Ω] [aux_sym_7861 L] (C : AuxNs3234 Ω L) {x x' : aux_sym_6440 L}
    (o : aux_sym_6440.aux_sym_9799 x x') (h : ∀ F, MeasurableSet F → aux_sym_6440.AuxNs6352 x x' (C.cell F)) (c : ℝ) : C.AuxNs6352 (x.step c) := by
  refine (C.aux_iff_lem_110 _).2 fun f => ((C.aux_lem_32421 f).aux_sym_6701 x).2 ?_ c
  have aux_sym_10934 : ∀ g, aux_sym_6129 x (C.aux_sym_5807 g) + aux_sym_6129 x' (C.aux_sym_5807 g) = 0 := fun g => by
    rw [aux_sym_876 x, aux_sym_876 x']
    exact (o.aux_sym_6701 _).1 fun a => h _ ((Lp.aestronglyMeasurable g).measurable_mk measurableSet_Ici)
  linarith [aux_sym_10934 f, aux_sym_10934 (-f), (C.aux_lem_32421 f).aux_le_lem_6218 x, (C.aux_lem_32421 f).aux_le_lem_6218 x']

namespace AuxStruct249
open AuxNs837
variable (d : AuxStruct249 ζ κ j E)

private theorem aux_eq_lem_520 (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).ζ (aux_decl_292 (aux_sym_253 0) i)) = ζ E (aux_sym_2275 n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [aux_eq_lem_4179, (d.b.X β).aux_sym_8186.bot, aux_eq_zero_lem_287, aux_eq_zero_lem_1105 h d.aux_sym_4795, aux_sym_2222, aux_sym_3844.aux_eq_zero_lem_1355]
  · have lt : i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [aux_eq_lem_10302 h d.aux_sym_4795 _ ⟨i, lt⟩, aux_sym_27] using d.b.zmod_fld_4 β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)

private theorem aux_eq_lem_16003 (β : σ) {i : ℕ} (hi : i ≤ j β) :
    aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).ζ (aux_decl_292 (aux_sym_253 1) (i + 1))) = ζ E (aux_sym_2275 n (β, true) (i + 1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.aux_sym_10197 β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans (aux_eq_lem_10302 h d.aux_sym_4795 (β, true) ⟨i, _⟩).symm

private theorem eq_of_zmod_lem_57 (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.aux_decl_299 β z).up = aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).ζ (aux_decl_292 (aux_sym_253 0 + z • aux_sym_253 1) (j β + 1))) :=
  congrArg (aux_sym_2222 (d.b.aux_sym_6360 β)) ((d.b.X β).aux_eq_lem_12524 z)

private theorem aux_eq_lem_11757 (β : σ) : (d.aux_decl_299 β 0).up = aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).ζ (aux_decl_292 (aux_sym_253 0) (j β + 1))) := by
  rw [eq_of_zmod_lem_57, _root_.zero_smul, add_zero]

private def aux_sym_326 : σ × Bool → AuxNs5727 W.M
  | (β, false) => d.aux_decl_299 β 0
  | (β, true) => d.aux_decl_272 β

private theorem aux_lem_24564 : ∀ q, (d.aux_sym_326 q).up = ζ E (aux_sym_2275 n q (j q.1 + 1))
  | (β, false) => (d.aux_eq_lem_11757 β).trans (d.aux_eq_lem_520 β le_rfl)
  | (β, true) => d.aux_eq_lem_16003 β le_rfl

private def aux_sym_2554 : AuxNs3234 (σ × Bool → ℝ) (W.M.Sub Unit) := d.C.aux_sym_254 (flat σ) (flat σ).measurable

private theorem aux_sym_7249 : ∃ f : σ × Bool → Lp ℝ 2 d.aux_sym_2554.ν,
    (∀ q, f q =ᵐ[d.aux_sym_2554.ν] fun x => x q) ∧ ∀ q, d.aux_sym_2554.aux_sym_5807 (f q) = ζ E (aux_sym_2275 n q (j q.1 + 1)) := by
  have cells : ∀ q a, d.aux_sym_2554.cell {x | a ≤ x q} = (d.aux_sym_326 q).up.step a ∧ d.aux_sym_2554.cell {x | a ≤ -x q} = (d.aux_sym_326 q).aux_sym_9054.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.aux_lem_23672.fld_1700 β a, d.aux_lem_23672.fld_417 β a⟩
    · exact ⟨d.aux_lem_23672.fld_1129 β a, d.aux_lem_23672.fld_2244 β a⟩
  choose f hf aux_sym_5807 _ using aux_sym_6440.aux_sym_7249 d.aux_sym_2554 cells
  exact ⟨f, hf, fun q => (aux_sym_5807 q).trans (d.aux_lem_24564 q)⟩

include d in
private theorem finset_of_nnreal_lem_6 (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    AuxNs285 (b • ζ E w ⊞₂ aux_sym_4518 Finset.univ fun q => a q • ζ E (aux_sym_2275 n q (j q.1 + 1))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.aux_sym_4795, ← sum_eq_of_nnreal_finset_lem_7 h d.aux_sym_4795, ← h.add E _ _ d.aux_sym_4795]
  exact d.ex.normal E _ d.aux_sym_4795

include d in
private theorem aux_eq_lem_5155 (q q' : σ × Bool) : aux_sym_6129 (ζ E (aux_sym_2275 n q (j q.1 + 1))) (ζ E (aux_sym_2275 n q' (j q'.1 + 1))) =
    if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [aux_eq_lem_7859 h d.aux_sym_4795 _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

private theorem measure_eq_lem_18 : d.aux_sym_2554.ν = Measure.pi fun q => gaussianReal 0 ((j q.1 + 1) * κ).toNNReal := by
  obtain ⟨f, hf, aux_sym_5807⟩ := d.aux_sym_7249
  rw [measure_eq_of_nnreal_finset_lem d.aux_sym_2554 hf aux_sym_5807 (fun a => by simpa using d.finset_of_nnreal_lem_6 0 a 0) fun q q' ne => by simp [d.aux_eq_lem_5155, ne]]
  simp only [← aux_sym_2604, d.aux_eq_lem_5155, ite_true]

theorem aux_decl_3 : d.C.ν = aux_sym_8265 j κ := (flat σ).map_measurableEquiv_injective (d.measure_eq_lem_18.trans (measure_eq_lem_17 j κ).symm)

private theorem aux_eq_lem_7900 (β : σ) : aux_sym_7006 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0 = (d.aux_decl_299 β (p ^ j β)).up := by
  rw [d.aux_eq_lem_10583, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast]

theorem aux_sym_4770 (β : σ) (c : ℝ) (F : Set (σ → ℝ)) (hF : MeasurableSet F) :
    (aux_sym_7006 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c =
      (aux_sym_7006 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (aux_sym_4028 ⁻¹' F) ⊔
        (aux_sym_7006 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (aux_sym_4028 ⁻¹' F)ᶜ := by
  rw [d.aux_eq_lem_7900]
  exact of_measurable_lem_44 (d.C.aux_sym_254 aux_sym_4028 measurable_lem_27) (d.aux_decl_299 β _).aux_sym_2786 (fun _ => d.of_measurable_zmod_lem_9 β _) c F hF
def auxDef_114 (β : σ) : W.M.F := aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).ζ (aux_decl_292 (aux_sym_253 0) (j β)) ⊞₂ (d.b.X β).ζ (aux_decl_292 (aux_sym_253 1) 1))
private theorem aux_eq_lem_7644 (β : σ) : d.auxDef_114 β = aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).ζ (auxDef_929 p (j β))) :=
  congrArg (aux_sym_2222 (d.b.aux_sym_6360 β)) (aux_eq_lem_13586 (d.b.X β).aux_sym_8186.toAuxStruct90)
theorem aux_sym_2765 (β : σ) : (d.aux_decl_299 β 0).up ⊞₂ (d.aux_decl_299 β (p ^ j β)).up = d.auxDef_114 β ⊞₂ (d.aux_decl_299 β 0).up := by
  rw [aux_eq_lem_11757, eq_of_zmod_lem_57, aux_eq_lem_7644, ← aux_sym_3844.aux_sym_1736, ← aux_sym_3844.aux_sym_1736, zmod_lem_103 (d.b.X β).aux_sym_8186.toAuxStruct90]

private theorem aux_lem_12621 (β β' : σ) {l : ℕ} (hl : l = 0 ∨ l = 1) :
    aux_sym_6440.AuxNs5301 (aux_sym_2222 (d.b.aux_sym_6360 β') ((d.b.X β').ζ (aux_decl_292 (aux_sym_253 l) (j β' + 1)))) (aux_sym_2222 (d.b.aux_sym_6360 β') ((d.b.X β').ζ (hyp 1 l)))
      (d.auxDef_114 β) := by
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 ((d.b.X β').ζ (aux_decl_292 (aux_sym_253 l) (j β' + 1))) ((d.b.X β').ζ (hyp 1 l)) :=
    (d.b.X β').aux_sym_8186.toAuxStruct90.aux_sym_2786 (.inl (aux_lem_21026 _ _)) (.inr (aux_lem_33376 1 l)) (aux_eq_lem_2083 (aux_sym_253 l : aux_sym_7019 p (j β')) ▸ aux_lem_18701 1 l)
  rw [aux_eq_lem_7644]
  rcases eq_or_ne β β' with rfl | ne
  · exact aux_lem_13510 _ _ aux_sym_2786 (aux_lem_8960 (d.b.X β).aux_sym_8186.toAuxStruct90 hl)
  · rw [(aux_lem_8935 _ _ aux_sym_2786).aux_sym_6701, d.b.aux_sym_8686 _ _ _ _ ne (.inl aux_lem_33233) (.inl (aux_lem_21026 _ _)),
      d.b.aux_sym_8686 _ _ _ _ ne (.inl aux_lem_33233) (.inr (aux_lem_33376 1 l)), add_zero]

theorem aux_lem_19563 (β : σ) (a : ℝ) : d.C.AuxNs6352 ((d.auxDef_114 β).step a) :=
  d.aux_lem_23672.aux_sym_10934 _ fun β' => ⟨by
    rw [AuxNs5727.AuxNs6352, aux_eq_lem_11757]
    exact d.aux_lem_12621 β β' (.inl rfl) a, d.aux_lem_12621 β β' (.inr rfl) a⟩

private def nnrealDef_196 (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  aux_sym_2275 n (β, false) (j β) + aux_sym_2275 n (β, true) 1 + aux_sym_2275 n (β, false) (j β + 1)

private theorem aux_sym_4110 (β : σ) : d.auxDef_114 β ⊞₂ (d.aux_decl_299 β 0).up = ζ E (nnrealDef_196 n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [auxDef_114, aux_sym_2222, aux_sym_3844.aux_sym_1736, nnrealDef_196, h.add E _ _ d.aux_sym_4795, h.add E _ _ d.aux_sym_4795, ← d.aux_eq_lem_520 β (j β).le_succ,
    ← d.aux_eq_lem_16003 β (Nat.zero_le _), ← d.aux_eq_lem_520 β le_rfl, aux_eq_lem_11757]

private theorem aux_lem_29127 (β : σ) (a : ℝ) : d.aux_sym_2554.AuxNs6352 ((ζ E (nnrealDef_196 n j β)).step a) := fun F hF => by
  obtain ⟨f, -, aux_sym_5807⟩ := d.aux_sym_7249
  rw [← d.aux_sym_4110, show (d.aux_decl_299 β 0).up = _ from d.aux_lem_24564 (β, false), ← aux_sym_5807]
  exact (d.aux_sym_2554.aux_eq_lem_3038 (fun b G hG => d.aux_lem_19563 β b _ ((flat σ).measurable hG)) _ 0).2 a F hF

private def aux_sym_4096 (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem sum_eq_lem_535 (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, aux_sym_4096 j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp only [aux_sym_4096, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

include d in
private theorem aux_eq_lem_5712 (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) : aux_sym_6129 (ζ E (aux_sym_2275 n q i)) (ζ E (nnrealDef_196 n j β)) =
    (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) + (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
      if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [nnrealDef_196, eq_of_nnreal_lem_14 h d.aux_sym_4795, eq_of_nnreal_lem_14 h d.aux_sym_4795, aux_eq_lem_7859 h d.aux_sym_4795 _ _ hi (d.lt β).le,
    aux_eq_lem_7859 h d.aux_sym_4795 _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), aux_eq_lem_7859 h d.aux_sym_4795 _ _ hi (d.lt β)]

include d in
private theorem aux_eq_lem_12256 (β : σ) (q : σ × Bool) :
    aux_sym_6129 (ζ E (aux_sym_2275 n q (j q.1 + 1))) (ζ E (nnrealDef_196 n j β)) = aux_sym_4096 j β q * ((j q.1 + 1) * κ) := by
  rw [d.aux_eq_lem_5712 β q (d.lt _), aux_sym_4096, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

include d in
private theorem aux_eq_lem_6438 (β : σ) : aux_sym_2804 (ζ E (nnrealDef_196 n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← aux_sym_2604]
  nth_rw 2 [nnrealDef_196]
  rw [eq_of_nnreal_lem_14 h d.aux_sym_4795, eq_of_nnreal_lem_14 h d.aux_sym_4795]
  simp only [aux_sym_876 (ζ E (nnrealDef_196 n j β))]
  rw [d.aux_eq_lem_5712 β _ (d.lt β).le, d.aux_eq_lem_5712 β _ ((Nat.zero_le _).trans_lt (d.lt β)), d.aux_eq_lem_5712 β _ (d.lt β)]
  simp
  ring

private theorem sum_eq_lem_215 (β : σ) :
    ∑ q, aux_sym_4096 j β q ^ 2 * ((j q.1 + 1) * κ) = (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  simp only [pow_two, mul_assoc, sum_eq_lem_535]
  simp [aux_sym_4096]
  field_simp
  ring

theorem aux_decl_243 (β : σ) (A : Set (AuxNs34 σ)) (a a' s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') :
    aux_sym_6360 (d.C.cell A ⊓ (aux_sym_7006 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step a') ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  obtain ⟨f, hf, aux_sym_5807⟩ := d.aux_sym_7249
  obtain ⟨μ, _, fst, h_step_14772, law⟩ := measurable_measure_eq_of_nnreal_lem d.aux_sym_2554 hf aux_sym_5807 (d.aux_lem_29127 β) (d.finset_of_nnreal_lem_6 _)
  have pos := d.ex.pos
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have aux_sym_4111 : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have inside : d.C.cell A ⊓ (d.aux_decl_299 β (p ^ j β)).up.step a' ≤ d.C.cell A ⊓ (ζ E (nnrealDef_196 n j β)).step (a + a') := by
    have low : d.C.cell A ≤ (d.aux_decl_299 β 0).up.step a := by
      rw [← d.aux_lem_23672.fld_1700]
      exact d.C.aux_le_lem_9417 hA (measurableSet_le measurable_const (by fun_prop)) (.of_forall fun ω hω => (h ω hω).1)
    rw [← d.aux_sym_4110, ← d.aux_sym_2765]
    exact le_inf inf_le_left ((inf_le_inf_right _ low).trans (aux_sym_6440.aux_le_lem_6193 _ _ a a'))
  have tail := exp_le_of_measurable_measure_lem μ (v := fun q => (j q.1 + 1) * κ) (r := aux_sym_4096 j β) (N := (4 * j β + 2) * κ) (w := 2 * κ)
    (fun q => by positivity) (by rw [sum_eq_lem_215]; nlinarith [aux_sym_4111.1]) (by positivity)
    (by rw [sum_eq_lem_215]; nlinarith [aux_sym_4111.2])
    (fun c b => by simpa only [d.aux_eq_lem_5155, d.aux_eq_lem_12256, d.aux_eq_lem_6438, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← pow_two] using law c b)
    hA' hs (a := a + a') fun x hx => by rw [sum_eq_lem_535]; exact (h _ hx).2
  rw [h_step_14772 _ _ hA', fst, show d.aux_sym_2554.ν = d.C.ν.map (flat σ) from rfl, map_measureReal_apply (flat σ).measurable hA',
    show d.aux_sym_2554.cell _ = d.C.cell (flat σ ⁻¹' _) from rfl, back, show 2 * (2 * κ) = 4 * κ by ring] at tail
  rw [d.aux_eq_lem_7900]
  exact (AuxStruct315.aux_sym_5520 inside).trans tail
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
