module

public import Proofs.Measure.MeasureMatrixFilter2
public import Proofs.Measure.MeasureTendstoNhdsDefs2
import Proofs.Finset.FinsetIff

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 aux_sym_3844

theorem aux_sym_1917.AuxNs6217.aux_lem_21369 {x : aux_sym_1917 aux_sym_247} {I I' : Finset aux_sym_247} (h : x.AuxNs6217 I) (h' : x.AuxNs6217 I')
    (hd : Disjoint I I') : x = .aux_sym_256 := by
  have h₀ := h.aux_lem_4 h'
  rw [Finset.disjoint_iff_inter_eq_empty.1 hd] at h₀
  funext t
  rw [AuxNs2836.aux_sym_24]
  split_ifs with ht
  · rw [h₀.neg t ht, AuxNs2836.finset_eq_lem_56, inf_bot_eq]
  · exact top_unique (AuxNs2836.finset_eq_lem_9.ge.trans (h₀.pos t (not_le.1 ht)))

theorem aux_sym_1917.ne_of_finset_lem_6 {I : Finset aux_sym_247} (hI : I.Nonempty) : aux_sym_1917.F (aux_sym_3124 I) ≠ .aux_sym_256 := fun e => by
  obtain ⟨n, hn⟩ := hI
  have h₁ : aux_sym_3124 I = ⊤ := by simpa [aux_sym_1917.F, aux_sym_1917.aux_sym_256, zero_lt_one.not_ge] using congrFun e 1
  have h₂ : aux_sym_3124 I (fun _ => 0) fun k => ⟨1, AuxClass.two_le k⟩ := h₁ ▸ trivial
  simpa [Fin.ext_iff] using AuxNs2836.aux_iff_lem_2007.1 h₂ n hn

namespace AuxNs6375
variable (m : AuxNs6375 aux_sym_247)

abbrev aux_sym_4681 (I : Finset aux_sym_247) (ι : Type) [Fintype ι] : Set (m.M.Sub ι) :=
  {S | AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs423 m.F I) ι S}
abbrev top (I : Finset aux_sym_247) : m.M.F := m.F (.F (aux_sym_3124 I))

variable {I I' : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247}
theorem aux_lem_6529 (hx : x.AuxNs423) (h : x.AuxNs6217 I) : AuxNs5889 (m.aux_sym_4681 I) (m.F x) :=
  fun a => .gen ⟨x, a, hx, h, rfl⟩
theorem of_finset_lem_303 (I : Finset aux_sym_247) : AuxNs5889 (m.aux_sym_4681 I) (m.top I) :=
  m.aux_lem_6529 (aux_sym_1917.aux_lem_23342 le_rfl) (aux_sym_1917.aux_lem_28911 le_rfl)
theorem eq_zero_of_finset_lem_16 (I : Finset aux_sym_247) : (m.top I).aux_sym_181 = 0 :=
  (m.rep.aux_sym_5814 aux_lem_12115 m.aux_lem_7770 (aux_sym_1917.aux_lem_23342 le_rfl)).1
theorem aux_eq_zero_lem_1865 (hI : I.Nonempty) (a : ℝ) : (m.top I).aux_decl_3 {a} = 0 :=
  m.rep.aux_eq_zero_lem_937 aux_lem_12115 m.aux_lem_7770 (aux_sym_1917.aux_lem_23342 le_rfl) (aux_sym_1917.ne_of_finset_lem_6 hI) a
theorem eq_of_nnreal_finset_lem_11 (I : Finset aux_sym_247) (ϱ : ℝ≥0) : m.F (aux_sym_1917.aux_sym_256.lift ϱ I) = ϱ • m.top I := by
  rw [m.eq_of_nnreal_finset_lem_3 aux_lem_12115.zero aux_sym_1917.aux_lem_14245, m.rep.zero, aux_sym_4274]
theorem eq_of_nnreal_lem_353 (h : x.AuxNs6217 I) {ϱ : ℝ} (h_step_2350 : 0 ≤ ϱ) (hc : (x.lift ϱ I).AuxNs423) (τ : ℝ≥0) :
    τ • m.top I ⊞₂ m.F (x.lift ϱ I) = m.F (x.lift (ϱ + τ) I) := by
  rw [← h.aux_eq_lem_207, m.eq_of_nnreal_finset_lem_3 hc (h.lift h_step_2350)]

section System
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (y y' : κ → aux_sym_1917 aux_sym_247) (β : κ → ℝ)

def finsetDef_256 (I I' : Finset aux_sym_247) (ϱ h_step_25787 : ℝ) : ℝ :=
  aux_sym_1282 v (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift h_step_25787 I')) β

omit [DecidableEq ρ] [Fintype κ] in
theorem aux_eq_lem_420 (ϱ h_step_25787 : ℝ) : m.finsetDef_256 v y y' β I I' ϱ h_step_25787 = m.finsetDef_256 v y' y β I' I h_step_25787 ϱ := by
  simp only [finsetDef_256, aux_sym_7494 (m.F ((y _).lift ϱ I))]

variable {v y y'} (aux_sym_6589 : matrixDef_298 v) (hd : Disjoint I I') (hy : ∀ i, (y i).AuxNs6217 I) (hy' : ∀ i, (y' i).AuxNs6217 I')
  {h_step_8403 : ℝ} (h₀ : 0 ≤ h_step_8403) (ch : ∀ ϱ ≥ h_step_8403, ∀ i, ((y i).lift ϱ I).AuxNs423) (ch' : ∀ ϱ ≥ h_step_8403, ∀ i, ((y' i).lift ϱ I').AuxNs423)
include hd hy hy' h₀ ch ch'

omit [DecidableEq ρ] in
theorem aux_lem_13830 {ϱ : ℝ} (h_step_2350 : h_step_8403 ≤ ϱ) : m.finsetDef_256 v y y' β I I' ϱ ϱ =
    integralCardDef m.F ((⟨v, fun i => (y i).add (y' i), β⟩ : aux_sym_10109 aux_sym_247 ρ κ).auxDef_11642 (aux_sym_1917.lift ϱ (I ∪ I'))) := by
  rw [aux_eq_lem_11755, finsetDef_256]
  congr 1
  funext i
  rw [← m.add I I' _ _ (ch ϱ h_step_2350 i) (ch' ϱ h_step_2350 i) ((hy i).lift (h₀.trans h_step_2350)) ((hy' i).lift (h₀.trans h_step_2350)) hd,
    ← aux_sym_1917.aux_lem_11425 (hy i) (hy' i) hd (h₀.trans h_step_2350)]
  rfl

include aux_sym_6589
theorem aux_le_lem_6455 {ϱ σ h_step_25787 : ℝ} (h_step_2350 : h_step_8403 ≤ ϱ) (hσ : ϱ ≤ σ) (h_step_11919 : h_step_8403 ≤ h_step_25787) :
    m.finsetDef_256 v y y' β I I' σ h_step_25787 ≤ m.finsetDef_256 v y y' β I I' ϱ h_step_25787 := by
  lift σ - ϱ to ℝ≥0 using sub_nonneg.2 hσ with τ hτ
  obtain rfl : σ = ϱ + τ := by rw [hτ]; ring
  have h := card_le_lem_114 m.mass aux_sym_6589 (τ • m.top I) (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift h_step_25787 I')) β
  rw [aux_sym_6440.aux_sym_1080, eq_zero_of_finset_lem_16, mul_zero, mul_zero, add_zero] at h
  refine le_of_eq_of_le ?_ h
  rw [finsetDef_256]
  congr 1
  funext i
  rw [← m.eq_of_nnreal_lem_353 (hy i) (h₀.trans h_step_2350) (ch ϱ h_step_2350 i)]
  exact Indep.aux_eq_lem_3409 (m.prod.aux_lem_150 hd) (AuxStruct26.aux_lem_6871 _) (AuxStruct26.aux_lem_6871 _)
    ((m.of_finset_lem_303 I).smul (AuxStruct26.aux_lem_6871 _) τ) (m.aux_lem_6529 (ch ϱ h_step_2350 i) ((hy i).lift (h₀.trans h_step_2350)))
    (m.aux_lem_6529 (ch' h_step_25787 h_step_11919 i) ((hy' i).lift (h₀.trans h_step_11919)))

theorem le_of_tendsto_nhds_lem_8 {L : ℝ} (lim : Tendsto (fun ϱ => m.finsetDef_256 v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ h_step_25787 : ℝ}
    (h_step_2350 : h_step_8403 ≤ ϱ) (h_step_11919 : h_step_8403 ≤ h_step_25787) : L ≤ m.finsetDef_256 v y y' β I I' ϱ h_step_25787 := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop h_step_25787] with σ h h'
  refine (m.aux_le_lem_6455 β aux_sym_6589 hd hy hy' h₀ ch ch' h_step_2350 h (h_step_11919.trans h')).trans ?_
  rw [aux_eq_lem_420, m.aux_eq_lem_420 v y]
  exact m.aux_le_lem_6455 β aux_sym_6589 hd.symm hy' hy h₀ ch' ch h_step_11919 h' h_step_2350

theorem card_mem_of_tendsto_nhds_lem {L : ℝ} (lim : Tendsto (fun ϱ => m.finsetDef_256 v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ : ℝ≥0}
    (h_step_2350 : h_step_8403 ≤ ϱ) {η : ℝ} (B : MatrixNnrealCardStruct (m.aux_sym_4681 I) (m.aux_sym_4681 I') (m.top I) (m.top I') ϱ η) :
    aux_sym_1282 v (fun i => B.G (m.F ((y i).lift ϱ I)) ⊞₂ B.G' (m.F ((y' i).lift ϱ I'))) β ∈
      Set.Icc (L - 2 * (Fintype.card ρ * η)) (m.finsetDef_256 v y y' β I I' ϱ ϱ + 2 * (Fintype.card ρ * η)) := by
  have s := fun i => m.aux_lem_6529 (ch ϱ h_step_2350 i) ((hy i).lift ϱ.coe_nonneg)
  have s' := fun i => m.aux_lem_6529 (ch' ϱ h_step_2350 i) ((hy' i).lift ϱ.coe_nonneg)
  have up : ∀ σ : ℝ≥0, h_step_8403 ≤ ϱ + σ := fun σ => h_step_2350.trans (le_add_of_nonneg_right σ.coe_nonneg)
  refine ⟨B.lower aux_sym_6589 _ _ β s s' (fun σ i => ?_) L fun τ σ => ?_, B.upper aux_sym_6589 _ _ β s s'⟩
  · rw [m.eq_of_nnreal_lem_353 (hy' i) ϱ.coe_nonneg (ch' ϱ h_step_2350 i)]
    exact m.aux_lem_6529 (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ)))
  · simp only [fun i => m.eq_of_nnreal_lem_353 (hy i) ϱ.coe_nonneg (ch ϱ h_step_2350 i),
      fun i => m.eq_of_nnreal_lem_353 (hy' i) ϱ.coe_nonneg (ch' ϱ h_step_2350 i)]
    exact m.le_of_tendsto_nhds_lem_8 β aux_sym_6589 hd hy hy' h₀ ch ch' lim (up τ) (up σ)
end System

variable {m} {ϱ : ℝ≥0} {η : ℝ} (B : MatrixNnrealCardStruct (m.aux_sym_4681 I) (m.aux_sym_4681 I') (m.top I) (m.top I') ϱ η)

open Classical in
def approx (x : aux_sym_1917 aux_sym_247) : B.N.F :=
  if x = .aux_sym_256 then 0 else if x.AuxNs6217 I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))

theorem aux_lem_28580 : approx B .aux_sym_256 = 0 := ite_eq_left rfl

theorem aux_lem_32352 (h : x.AuxNs6217 I) (hc : (x.lift ϱ I).AuxNs423) : AuxNs5889 B.𝒱 (approx B x) := by
  rw [approx, ite_eq_left h]
  split_ifs
  exacts [.aux_sym_256 B.closed, B.steps _ (m.aux_lem_6529 hc (h.lift ϱ.coe_nonneg))]

theorem aux_lem_8567 (hd : Disjoint I I') (h : x.AuxNs6217 I') (hc : (x.lift ϱ I').AuxNs423) :
    AuxNs5889 B.aux_sym_2726 (approx B x) := by
  rw [approx]
  split_ifs with h₀ h₁
  exacts [.aux_sym_256 B.closed', absurd (h₁.aux_lem_21369 h hd) h₀,
    B.steps' _ (m.aux_lem_6529 hc (h.lift ϱ.coe_nonneg))]

open Classical in
theorem dist_le_lem_155 (x : aux_sym_1917 aux_sym_247) :
    dist (approx B x) (B.G (m.F ((if x.AuxNs6217 I then x else .aux_sym_256).lift ϱ I)) ⊞₂
      B.G' (m.F ((if x.AuxNs6217 I then .aux_sym_256 else x).lift ϱ I'))) ≤ 2 * η := by
  have h₁ := B.small
  have h₂ := B.aux_sym_6681
  have h₃ := (aux_sym_6881 _).trans h₁
  rw [approx]
  split_ifs with h₀ h h
  · subst h₀
    have := dist_lem_19 0 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [aux_sym_4274, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    rw [eq_of_nnreal_finset_lem_11, eq_of_nnreal_finset_lem_11]
    exact this.trans (by rw [two_mul]; exact add_le_add h₁ h₂)
  · exact absurd (h₀ ▸ aux_sym_1917.aux_lem_14245) h
  · rw [eq_of_nnreal_finset_lem_11, dist_eq_lem_127]; linarith
  · rw [eq_of_nnreal_finset_lem_11, aux_sym_7494, dist_eq_lem_127]; linarith

theorem AuxNs424.tendsto_nhds_lem {J : auxDef_6965 aux_sym_247} (aux_sym_5952 : m.AuxNs424 J) (hd : Disjoint I I')
    (B : ∀ n : ℕ, MatrixNnrealCardStruct (m.aux_sym_4681 I) (m.aux_sym_4681 I') (m.top I) (m.top I') n (1 / (n + 1)))
    {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 aux_sym_247 ρ κ)
    (hs : s.AuxNs91 fun x => x.AuxNs6217 I ∨ x.AuxNs6217 I') :
    Tendsto (fun n => integralCardDef (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨v, x, β⟩ := s
  have aux_sym_6589 : matrixDef_298 v := hs.2
  set y : κ → aux_sym_1917 aux_sym_247 := fun i => if (x i).AuxNs6217 I then x i else .aux_sym_256 with hy₀
  set y' : κ → aux_sym_1917 aux_sym_247 := fun i => if (x i).AuxNs6217 I then .aux_sym_256 else x i with h_step_34729
  have hy : ∀ i, (y i).AuxNs6217 I := fun i => by
    simp only [hy₀]; split_ifs with h
    exacts [h, aux_sym_1917.aux_lem_14245]
  have hy' : ∀ i, (y' i).AuxNs6217 I' := fun i => by
    simp only [h_step_34729]; split_ifs with h
    exacts [aux_sym_1917.aux_lem_14245, (hs.1 i).resolve_left h]
  have sum : (fun i => (y i).add (y' i)) = x := funext fun i => by
    simp only [hy₀, h_step_34729]; split_ifs
    exacts [aux_sym_1917.aux_sym_627 _, (aux_sym_1917.add_comm' _ _).trans (aux_sym_1917.aux_sym_627 _)]
  have on : aux_sym_10109.aux_sym_7508 ⟨v, x, β⟩ (I ∪ I') := fun i => sum ▸ (hy i).add (hy' i) hd
  obtain ⟨h_step_8403, h_step_54613⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_all.2 fun i => (hy i).eventually_filter_lem_13).and
      (eventually_all.2 fun i => (hy' i).eventually_filter_lem_13)))
  have h₀ := (h_step_54613 h_step_8403 le_rfl).1
  have ch := fun ϱ h => (h_step_54613 ϱ h).2.1
  have ch' := fun ϱ h => (h_step_54613 ϱ h).2.2
  have lim : Tendsto (fun ϱ => m.finsetDef_256 v y y' β I I' ϱ ϱ) atTop (𝓝 (J ⟨v, x, β⟩)) := by
    refine (aux_sym_5952 ⟨v, x, β⟩ (I ∪ I') ⟨fun i => ⟨_, on i⟩, aux_sym_6589⟩ on).congr' ?_
    filter_upwards [eventually_ge_atTop h_step_8403] with ϱ h_step_2350
    rw [m.aux_lem_13830 β hd hy hy' h₀ ch ch' h_step_2350, sum]
  have err : Tendsto (fun n : ℕ => 2 * (Fintype.card ρ + Fintype.card κ : ℝ) * (1 / (n + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * (Fintype.card ρ + Fintype.card κ : ℝ))
  have aux_sym_3679 : ∀ n : ℕ, |integralCardDef (approx (B n)) ⟨v, x, β⟩ - aux_sym_1282 v (fun i => (B n).G (m.F ((y i).lift (n : ℝ≥0) I)) ⊞₂
      (B n).G' (m.F ((y' i).lift (n : ℝ≥0) I'))) β| ≤ Fintype.card κ * (2 * (1 / (n + 1))) := fun n => by
    rw [aux_eq_lem_11755]
    refine (dist_sum_le_lem_12 (B n).mass aux_sym_6589 _ _ β).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => dist_le_lem_155 (B n) (x i)
  have aux_sym_9646 : ∀ᶠ n : ℕ in atTop, h_step_8403 ≤ (n : ℝ≥0) := tendsto_natCast_atTop_atTop.eventually_ge_atTop h_step_8403
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using err.const_sub (J ⟨v, x, β⟩))
    (by simpa using (lim.comp tendsto_natCast_atTop_atTop).add err) ?_ ?_
  · filter_upwards [aux_sym_9646] with n hn
    have h₁ := (m.card_mem_of_tendsto_nhds_lem β aux_sym_6589 hd hy hy' h₀ ch ch' lim hn (B n)).1
    have h₂ := (abs_le.1 (aux_sym_3679 n)).1
    simp only [one_div] at h₁ h₂
    linarith
  · filter_upwards [aux_sym_9646] with n hn
    have h₁ := (m.card_mem_of_tendsto_nhds_lem β aux_sym_6589 hd hy hy' h₀ ch ch' lim hn (B n)).2
    have h₂ := (abs_le.1 (aux_sym_3679 n)).2
    simp only [one_div, NNReal.coe_natCast] at h₁ h₂
    linarith

end AuxNs6375
end aux_sym_4249
