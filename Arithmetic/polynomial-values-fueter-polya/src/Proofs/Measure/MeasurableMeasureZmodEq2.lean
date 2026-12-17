import Proofs.Measure.MeasureMvpolyTrace
import Proofs.Measure.MeasurableMeasureZmod2
import Proofs.Measure.MeasurableMeasureComplexLe
import Proofs.Submodule.SubmoduleZmodPrime
import Proofs.ZMod.ZmodPrimeNnreal7
import Proofs.Measure.MeasureFilterEnnrealEq5
import Proofs.Measure.MeasureIntegrableIntegralLe20

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.aux_sym_3844 aux_sym_4249.AuxStruct26 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096
open aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs837

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs1028.AuxNs5297 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)}

section AuxNs3089
variable (d : AuxStruct249 ζ κ j E)

private theorem aux_eq_lem_1815 (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).ζ (aux_decl_292 (aux_sym_253 0) i)) = ζ E (aux_sym_2275 n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [aux_eq_lem_4179, (d.b.X β).aux_sym_8186.bot, aux_eq_zero_lem_287, aux_eq_zero_lem_1105 h d.aux_sym_4795, aux_sym_2222, aux_sym_3844.aux_eq_zero_lem_1355]
  · have lt : i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [aux_eq_lem_10302 h d.aux_sym_4795 _ ⟨i, lt⟩, aux_sym_27] using
      d.b.zmod_fld_4 β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)

private theorem aux_eq_lem_11044 (β : σ) {i : ℕ} (hi : i ≤ j β) :
    aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).ζ (aux_decl_292 (aux_sym_253 1) (i + 1))) = ζ E (aux_sym_2275 n (β, true) (i + 1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.aux_sym_10197 β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans
    (aux_eq_lem_10302 h d.aux_sym_4795 (β, true) ⟨i, _⟩).symm

private theorem aux_lem_29941 (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.aux_decl_299 β z).up = aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).ζ (aux_decl_292 (aux_sym_253 0 + z • aux_sym_253 1) (j β + 1))) :=
  congrArg (aux_sym_2222 (d.b.aux_sym_6360 β)) ((d.b.X β).aux_eq_lem_12524 z)

private theorem aux_eq_lem_5478 (β : σ) :
    (d.aux_decl_299 β 0).up = aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).ζ (aux_decl_292 (aux_sym_253 0) (j β + 1))) := by
  rw [aux_lem_29941, _root_.zero_smul, add_zero]

private def auxDef_2371 : σ × Bool → aux_sym_4249.AuxNs4096.AuxNs5727 W.M
  | (β, false) => d.aux_decl_299 β 0
  | (β, true) => d.aux_decl_272 β

private theorem aux_eq_lem_14971 : ∀ q, (auxDef_2371 d q).up = ζ E (aux_sym_2275 n q (j q.1 + 1))
  | (β, false) => (aux_eq_lem_5478 d β).trans (aux_eq_lem_1815 d β le_rfl)
  | (β, true) => aux_eq_lem_11044 d β le_rfl

private def auxDef_11824 : AuxNs3234 (σ × Bool → ℝ) (W.M.Sub Unit) :=
  d.C.aux_sym_254 (flat σ) (flat σ).measurable

private theorem aux_eq_lem_489 : ∃ f : σ × Bool → Lp ℝ 2 (auxDef_11824 d).ν,
    (∀ q, f q =ᵐ[(auxDef_11824 d).ν] fun x => x q) ∧
      ∀ q, (auxDef_11824 d).aux_sym_5807 (f q) = ζ E (aux_sym_2275 n q (j q.1 + 1)) := by
  have cells : ∀ q a, (auxDef_11824 d).cell {x | a ≤ x q} = (auxDef_2371 d q).up.step a ∧
      (auxDef_11824 d).cell {x | a ≤ -x q} = (auxDef_2371 d q).aux_sym_9054.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.aux_lem_23672.fld_1700 β a, d.aux_lem_23672.fld_417 β a⟩
    · exact ⟨d.aux_lem_23672.fld_1129 β a, d.aux_lem_23672.fld_2244 β a⟩
  choose f hf aux_sym_5807 _ using aux_sym_6440.aux_sym_7249 (auxDef_11824 d) cells
  exact ⟨f, hf, fun q => (aux_sym_5807 q).trans (aux_eq_lem_14971 d q)⟩

include d in
private theorem finset_of_nnreal_lem_3 (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    AuxNs285 (b • ζ E w ⊞₂ aux_sym_4518 Finset.univ fun q => a q • ζ E (aux_sym_2275 n q (j q.1 + 1))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.aux_sym_4795, ← sum_eq_of_nnreal_finset_lem_7 h d.aux_sym_4795, ← h.add E _ _ d.aux_sym_4795]
  exact d.ex.normal E _ d.aux_sym_4795

include d in
private theorem aux_eq_lem_14420 (q q' : σ × Bool) :
    aux_sym_6129 (ζ E (aux_sym_2275 n q (j q.1 + 1))) (ζ E (aux_sym_2275 n q' (j q'.1 + 1))) =
      if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [aux_eq_lem_7859 h d.aux_sym_4795 _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

private def nnrealDef_39 (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  aux_sym_2275 n (β, false) (j β) + aux_sym_2275 n (β, true) 1 + aux_sym_2275 n (β, false) (j β + 1)

private theorem aux_sym_4110 (β : σ) : d.auxDef_114 β ⊞₂ (d.aux_decl_299 β 0).up = ζ E (nnrealDef_39 n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [AuxStruct249.auxDef_114, aux_sym_2222, aux_sym_3844.aux_sym_1736, nnrealDef_39, h.add E _ _ d.aux_sym_4795, h.add E _ _ d.aux_sym_4795,
    ← aux_eq_lem_1815 d β (j β).le_succ, ← aux_eq_lem_11044 d β (Nat.zero_le _),
    ← aux_eq_lem_1815 d β le_rfl, aux_eq_lem_5478]

private theorem aux_lem_29127 (β : σ) (a : ℝ) :
    (auxDef_11824 d).AuxNs6352 ((ζ E (nnrealDef_39 n j β)).step a) := fun F hF => by
  obtain ⟨f, -, aux_sym_5807⟩ := aux_eq_lem_489 d
  rw [← aux_sym_4110 d, show (d.aux_decl_299 β 0).up = _ from aux_eq_lem_14971 d (β, false), ← aux_sym_5807]
  exact ((auxDef_11824 d).aux_eq_lem_3038 (fun b G hG => d.aux_lem_19563 β b _ ((flat σ).measurable hG)) _
    0).2 a F hF

private def auxDef_10774 (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem sum_eq_lem_516 (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, auxDef_10774 j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp only [auxDef_10774, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

include d in
private theorem aux_eq_lem_8448 (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) :
    aux_sym_6129 (ζ E (aux_sym_2275 n q i)) (ζ E (nnrealDef_39 n j β)) =
      (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) +
        (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
        if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [nnrealDef_39, eq_of_nnreal_lem_14 h d.aux_sym_4795, eq_of_nnreal_lem_14 h d.aux_sym_4795, aux_eq_lem_7859 h d.aux_sym_4795 _ _ hi (d.lt β).le,
    aux_eq_lem_7859 h d.aux_sym_4795 _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), aux_eq_lem_7859 h d.aux_sym_4795 _ _ hi (d.lt β)]

include d in
private theorem aux_lem_23829 (β : σ) (q : σ × Bool) :
    aux_sym_6129 (ζ E (aux_sym_2275 n q (j q.1 + 1))) (ζ E (nnrealDef_39 n j β)) =
      auxDef_10774 j β q * ((j q.1 + 1) * κ) := by
  rw [aux_eq_lem_8448 d β q (d.lt _), auxDef_10774, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

include d in
private theorem aux_eq_lem_2762 (β : σ) : aux_sym_2804 (ζ E (nnrealDef_39 n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← aux_sym_2604]
  nth_rw 2 [nnrealDef_39]
  rw [eq_of_nnreal_lem_14 h d.aux_sym_4795, eq_of_nnreal_lem_14 h d.aux_sym_4795]
  simp only [aux_sym_876 (ζ E (nnrealDef_39 n j β))]
  rw [aux_eq_lem_8448 d β _ (d.lt β).le, aux_eq_lem_8448 d β _ ((Nat.zero_le _).trans_lt (d.lt β)),
    aux_eq_lem_8448 d β _ (d.lt β)]
  simp
  ring

private theorem sum_lem_135 (β : σ) :
    ∑ q, auxDef_10774 j β q ^ 2 * ((j q.1 + 1) * κ) =
      (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  simp only [pow_two, mul_assoc, sum_eq_lem_516]
  simp [auxDef_10774]
  field_simp
  ring

private theorem aux_lem_14808 (β : σ) (c : ℝ) :
    d.C.AuxNs6352 ((d.auxDef_114 β ⊞₂ (d.aux_decl_299 β 0).up).step c) := fun F hF => by
  have h := aux_lem_29127 d β c ((flat σ).symm ⁻¹' F) ((flat σ).symm.measurable hF)
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' F) = F := by ext; simp
  change _ = _ ⊓ d.C.cell (flat σ ⁻¹' _) ⊔ _ ⊓ d.C.cell (flat σ ⁻¹' _ᶜ) at h
  rwa [Set.preimage_compl, back, ← aux_sym_4110 d] at h

private theorem aux_le_lem_6191 (β : σ) (c c' : ℝ) :
    d.C.cell {ω | c ≤ (ω β).1} ⊓ (aux_sym_7006 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c' ≤
      (d.auxDef_114 β ⊞₂ (d.aux_decl_299 β 0).up).step (c + c') := by
  rw [d.aux_eq_lem_10583, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast, d.aux_lem_23672.fld_1700, ← d.aux_sym_2765]
  exact aux_sym_6440.aux_le_lem_6193 _ _ c c'

private theorem aux_le_lem_8554 (β : σ) (A : Set (AuxNs34 σ)) (c s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) :
    aux_sym_6360 (d.C.cell A ⊓ (d.auxDef_114 β ⊞₂ (d.aux_decl_299 β 0).up).step c) ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  obtain ⟨f, hf, aux_sym_5807⟩ := aux_eq_lem_489 d
  obtain ⟨μ, _, fst, h_step_14772, law⟩ :=
    measurable_measure_eq_of_nnreal_lem (auxDef_11824 d) hf aux_sym_5807 (aux_lem_29127 d β) (finset_of_nnreal_lem_3 d _)
  have pos := d.ex.pos
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have aux_sym_4111 : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have tail := exp_le_of_measurable_measure_lem μ (v := fun q => (j q.1 + 1) * κ) (r := auxDef_10774 j β)
    (N := (4 * j β + 2) * κ) (w := 2 * κ) (fun q => by positivity)
    (by rw [sum_lem_135]; nlinarith [aux_sym_4111.1]) (by positivity)
    (by rw [sum_lem_135]; nlinarith [aux_sym_4111.2])
    (fun c b => by simpa only [aux_eq_lem_14420 d, aux_lem_23829 d, aux_eq_lem_2762 d, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← pow_two] using law c b)
    hA' hs (a := c) fun x hx => by rw [sum_eq_lem_516]; exact h _ hx
  rw [h_step_14772 _ _ hA', fst, show (auxDef_11824 d).ν = d.C.ν.map (flat σ) from rfl,
    map_measureReal_apply (flat σ).measurable hA',
    show (auxDef_11824 d).cell _ = d.C.cell (flat σ ⁻¹' _) from rfl,
    back, show 2 * (2 * κ) = 4 * κ by ring] at tail
  rw [aux_sym_4110 d]
  exact tail

end AuxNs3089

theorem aux_lem_17599 : zmodPrimeDef := fun _ _ _ _ _ _ _ _ _ _ _ _ d =>
  ⟨{ d.aux_sym_3431 with
    Ξ := fun β c => (d.auxDef_114 β ⊞₂ (d.aux_decl_299 β 0).up).step c
    aux_sym_10934 := aux_lem_14808 d
    inf_le := aux_le_lem_6191 d
    tail := fun β A c s hA hs h => aux_le_lem_8554 d β A c s hA hs h }, rfl⟩

end aux_sym_5167.AuxNs6095
