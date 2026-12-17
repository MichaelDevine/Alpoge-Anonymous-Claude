module
public import Proofs.Measure.MeasureMatrixFilter14
public import Proofs.Measure.MeasureTendstoNhdsDefs2
import Proofs.Finset.FinsetIff3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 aux_sym_3844

theorem aux_sym_1917.AuxNs6217.aux_lem_21369 {x : aux_sym_1917 aux_sym_247} {I I' : Finset aux_sym_247} (h : x.AuxNs6217 I) (h' : x.AuxNs6217 I')
    (hd : Disjoint I I') : x = .aux_sym_256 := by
  funext t
  rw [AuxNs2836.aux_sym_24]
  split_ifs with ht
  ·
    refine le_bot_iff.1 fun ω ω' e => funext fun n => ?_
    by_cases hn : n ∈ I
    · exact AuxNs2836.aux_sym_8342.1 (((h'.neg t ht).le.trans inf_le_right) e) n
        (Finset.disjoint_left.1 hd hn)
    · exact AuxNs2836.aux_sym_8342.1 (((h.neg t ht).le.trans inf_le_right) e) n hn
  ·
    refine top_unique fun ω ω' _ => ?_
    let h_step_19949 : auxDef_77 aux_sym_247 := fun n => if n ∈ I then ω n else ω' n
    have e₁ : aux_sym_3124 I ω h_step_19949 := AuxNs2836.aux_iff_lem_2007.2 fun n hn => by simp [h_step_19949, hn]
    have e₂ : aux_sym_3124 I' h_step_19949 ω' := AuxNs2836.aux_iff_lem_2007.2 fun n hn => by
      simp [h_step_19949, Finset.disjoint_right.1 hd hn]
    exact (x t).iseqv.trans (h.pos t (not_le.1 ht) e₁) (h'.pos t (not_le.1 ht) e₂)

theorem aux_sym_1917.ne_of_finset_lem_6 {I : Finset aux_sym_247} (hI : I.Nonempty) : aux_sym_1917.F (aux_sym_3124 I) ≠ .aux_sym_256 := by
  intro h
  have e := congrFun h 1
  norm_num [aux_sym_1917.aux_sym_256, aux_sym_1917.F] at e
  obtain ⟨n, hn⟩ := hI
  have two := AuxClass.two_le n
  let ω : auxDef_77 aux_sym_247 := fun k => ⟨0, by have := AuxClass.two_le k; omega⟩
  let ω' : auxDef_77 aux_sym_247 := Function.update ω n ⟨1, by omega⟩
  have : aux_sym_3124 I ω ω' := e.ge (by trivial)
  have := congrArg Fin.val (AuxNs2836.aux_iff_lem_2007.1 this n hn)
  simp [ω', ω] at this
  omega

namespace AuxNs6375
variable (m : AuxNs6375 aux_sym_247)

abbrev aux_sym_4681 (I : Finset aux_sym_247) (ι : Type) [Fintype ι] : Set (m.M.Sub ι) :=
  {S | AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs423 m.F I) ι S}
abbrev top (I : Finset aux_sym_247) : m.M.F := m.F (.F (aux_sym_3124 I))

variable {I I' : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247}
theorem aux_lem_6529 (hx : x.AuxNs423) (h : x.AuxNs6217 I) : AuxNs5889 (m.aux_sym_4681 I) (m.F x) :=
  fun a => AuxStruct26.AuxNs457.gen ⟨x, a, hx, h, rfl⟩
theorem of_finset_lem_303 (I : Finset aux_sym_247) : AuxNs5889 (m.aux_sym_4681 I) (m.top I) :=
  m.aux_lem_6529 (aux_sym_1917.aux_lem_23342 le_rfl) (aux_sym_1917.aux_lem_28911 le_rfl)
theorem eq_zero_of_finset_lem_16 (I : Finset aux_sym_247) : (m.top I).aux_sym_181 = 0 :=
  ((AuxNs1559.aux_lem_53 m.mass aux_lem_12115 m.normal).2.1 _ (aux_sym_1917.aux_lem_23342 le_rfl)).1
theorem aux_eq_zero_lem_1865 (hI : I.Nonempty) (a : ℝ) : (m.top I).aux_decl_3 {a} = 0 :=
  m.rep.aux_eq_zero_lem_937 aux_lem_12115 m.aux_lem_7770 (aux_sym_1917.aux_lem_23342 le_rfl) (aux_sym_1917.ne_of_finset_lem_6 hI) a
theorem eq_of_nnreal_finset_lem_11 (I : Finset aux_sym_247) (ϱ : ℝ≥0) : m.F (aux_sym_1917.aux_sym_256.lift ϱ I) = ϱ • m.top I := by
  rw [m.eq_of_nnreal_finset_lem_3 aux_lem_12115.zero aux_sym_1917.aux_lem_14245 ϱ,
    (AuxNs1559.aux_lem_53 m.mass aux_lem_12115 m.normal).1, aux_sym_10020.aux_sym_4274]
theorem eq_of_nnreal_lem_353 (h : x.AuxNs6217 I) {ϱ : ℝ} (h_step_2350 : 0 ≤ ϱ) (hc : (x.lift ϱ I).AuxNs423) (τ : ℝ≥0) :
    τ • m.top I ⊞₂ m.F (x.lift ϱ I) = m.F (x.lift (ϱ + τ) I) := by
  rw [← h.aux_eq_lem_207 ϱ τ]
  exact (m.eq_of_nnreal_finset_lem_3 hc (h.lift h_step_2350) τ).symm

section System
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (y y' : κ → aux_sym_1917 aux_sym_247) (β : κ → ℝ)

def finsetDef_256 (I I' : Finset aux_sym_247) (ϱ h_step_25787 : ℝ) : ℝ :=
  aux_sym_1282 v (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift h_step_25787 I')) β

omit [DecidableEq ρ] [Fintype κ] in
theorem aux_eq_lem_420 (ϱ h_step_25787 : ℝ) : m.finsetDef_256 v y y' β I I' ϱ h_step_25787 = m.finsetDef_256 v y' y β I' I h_step_25787 ϱ :=
  congrArg (fun z => aux_sym_1282 v z β) (funext fun _ => aux_sym_10020.aux_sym_7494 _ _)

variable {v y y'} (aux_sym_6589 : matrixDef_298 v) (hd : Disjoint I I') (hy : ∀ i, (y i).AuxNs6217 I) (hy' : ∀ i, (y' i).AuxNs6217 I')
  {h_step_8403 : ℝ} (h₀ : 0 ≤ h_step_8403) (ch : ∀ ϱ ≥ h_step_8403, ∀ i, ((y i).lift ϱ I).AuxNs423) (ch' : ∀ ϱ ≥ h_step_8403, ∀ i, ((y' i).lift ϱ I').AuxNs423)
include hd hy hy' h₀ ch ch'

omit [DecidableEq ρ] in
theorem aux_lem_13830 {ϱ : ℝ} (h_step_2350 : h_step_8403 ≤ ϱ) : m.finsetDef_256 v y y' β I I' ϱ ϱ =
    integralCardDef m.F ((⟨v, fun i => (y i).add (y' i), β⟩ : aux_sym_10109 aux_sym_247 ρ κ).auxDef_11642 (aux_sym_1917.lift ϱ (I ∪ I'))) := by
  have h_step_41078 := h₀.trans h_step_2350
  rw [finsetDef_256, aux_eq_lem_11755]
  refine congrArg (fun z => aux_sym_1282 v z β) (funext fun i => ?_)
  show _ = m.F (((y i).add (y' i)).lift ϱ (I ∪ I'))
  rw [aux_sym_1917.aux_lem_11425 (hy i) (hy' i) hd h_step_41078,
    m.add I I' _ _ (ch ϱ h_step_2350 i) (ch' ϱ h_step_2350 i) ((hy i).lift h_step_41078) ((hy' i).lift h_step_41078) hd]

omit [DecidableEq ρ] [Fintype κ] in
private theorem of_nnreal_lem_280 {ϱ h_step_25787 : ℝ} (h_step_2350 : h_step_8403 ≤ ϱ) (h_step_11919 : h_step_8403 ≤ h_step_25787) (τ : ℝ≥0) :
    m.finsetDef_256 v y y' β I I' (ϱ + τ) h_step_25787 =
      aux_sym_1282 v (fun i => τ • m.top I ⊞₂ (m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift h_step_25787 I'))) β := by
  have h_step_41078 := h₀.trans h_step_2350
  rw [finsetDef_256]
  refine congrArg (fun z => aux_sym_1282 v z β) (funext fun i => ?_)
  rw [← m.eq_of_nnreal_lem_353 (hy i) h_step_41078 (ch ϱ h_step_2350 i) τ]
  exact aux_sym_3844.Indep.aux_eq_lem_3409 (fun S hS T hT => m.prod I I' hd S T hS hT)
    (AuxStruct26.aux_lem_6871 _) (AuxStruct26.aux_lem_6871 _)
    ((m.of_finset_lem_303 I).smul (AuxStruct26.aux_lem_6871 _) τ)
    (m.aux_lem_6529 (ch ϱ h_step_2350 i) ((hy i).lift h_step_41078))
    (m.aux_lem_6529 (ch' h_step_25787 h_step_11919 i) ((hy' i).lift (h₀.trans h_step_11919)))

include aux_sym_6589
theorem aux_le_lem_6455 {ϱ σ h_step_25787 : ℝ} (h_step_2350 : h_step_8403 ≤ ϱ) (hσ : ϱ ≤ σ) (h_step_11919 : h_step_8403 ≤ h_step_25787) :
    m.finsetDef_256 v y y' β I I' σ h_step_25787 ≤ m.finsetDef_256 v y y' β I I' ϱ h_step_25787 := by
  obtain ⟨τ, rfl⟩ : ∃ τ : ℝ≥0, σ = ϱ + τ := ⟨(σ - ϱ).toNNReal, by rw [Real.coe_toNNReal _ (sub_nonneg.2 hσ), add_sub_cancel]⟩
  have add := of_nnreal_lem_280 m (v := v) β hd hy hy' h₀ ch ch' h_step_2350 h_step_11919
  have aux_sym_7227 := add 0
  rw [NNReal.coe_zero, add_zero] at aux_sym_7227
  rw [add, aux_sym_7227]
  exact nnreal_lem_50 m.mass aux_sym_6589 (m.eq_zero_of_finset_lem_16 I) _ β (zero_le : 0 ≤ τ)

theorem le_of_tendsto_nhds_lem_8 {L : ℝ} (lim : Tendsto (fun ϱ => m.finsetDef_256 v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ h_step_25787 : ℝ}
    (h_step_2350 : h_step_8403 ≤ ϱ) (h_step_11919 : h_step_8403 ≤ h_step_25787) : L ≤ m.finsetDef_256 v y y' β I I' ϱ h_step_25787 := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop h_step_25787] with s h₁ h₂
  calc _ ≤ m.finsetDef_256 v y y' β I I' ϱ s :=
        aux_le_lem_6455 m β aux_sym_6589 hd hy hy' h₀ ch ch' h_step_2350 h₁ (h_step_11919.trans h₂)
    _ ≤ _ := by
        simpa only [aux_eq_lem_420 m v y'] using aux_le_lem_6455 m β aux_sym_6589 hd.symm hy' hy h₀ ch' ch h_step_11919 h₂ h_step_2350

theorem card_mem_of_tendsto_nhds_lem {L : ℝ} (lim : Tendsto (fun ϱ => m.finsetDef_256 v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ : ℝ≥0}
    (h_step_2350 : h_step_8403 ≤ ϱ) {η : ℝ} (B : MatrixNnrealCardStruct (m.aux_sym_4681 I) (m.aux_sym_4681 I') (m.top I) (m.top I') ϱ η) :
    aux_sym_1282 v (fun i => B.G (m.F ((y i).lift ϱ I)) ⊞₂ B.G' (m.F ((y' i).lift ϱ I'))) β ∈
      Set.Icc (L - 2 * (Fintype.card ρ * η)) (m.finsetDef_256 v y y' β I I' ϱ ϱ + 2 * (Fintype.card ρ * η)) := by
  have aux_sym_6198 := fun i => m.aux_lem_6529 (ch ϱ h_step_2350 i) ((hy i).lift ϱ.2)
  have aux_sym_6682 := fun i => m.aux_lem_6529 (ch' ϱ h_step_2350 i) ((hy' i).lift ϱ.2)
  have up : ∀ τ : ℝ≥0, h_step_8403 ≤ ϱ + τ := fun τ => le_add_of_le_of_nonneg h_step_2350 τ.2
  refine ⟨B.lower aux_sym_6589 _ _ β aux_sym_6198 aux_sym_6682 (fun σ i => ?_) L (fun τ σ => ?_), B.upper aux_sym_6589 _ _ β aux_sym_6198 aux_sym_6682⟩
  · convert m.aux_lem_6529 (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ))) using 1
    exact m.eq_of_nnreal_lem_353 (hy' i) ϱ.2 (ch' ϱ h_step_2350 i) σ
  · convert le_of_tendsto_nhds_lem_8 m β aux_sym_6589 hd hy hy' h₀ ch ch' lim (up τ) (up σ) using 1
    exact congrArg (fun z => aux_sym_1282 v z β) (funext fun i => congrArg₂ aux_sym_10020.box
      (m.eq_of_nnreal_lem_353 (hy i) ϱ.2 (ch ϱ h_step_2350 i) τ) (m.eq_of_nnreal_lem_353 (hy' i) ϱ.2 (ch' ϱ h_step_2350 i) σ))
end System

variable {m} {ϱ : ℝ≥0} {η : ℝ} (B : MatrixNnrealCardStruct (m.aux_sym_4681 I) (m.aux_sym_4681 I') (m.top I) (m.top I') ϱ η)

open Classical in
def approx (x : aux_sym_1917 aux_sym_247) : B.N.F :=
  if x = .aux_sym_256 then 0 else if x.AuxNs6217 I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))

theorem aux_lem_28580 : approx B .aux_sym_256 = 0 := by
  simp [approx]

theorem aux_lem_32352 (h : x.AuxNs6217 I) (hc : (x.lift ϱ I).AuxNs423) : AuxNs5889 B.𝒱 (approx B x) := by
  unfold approx
  split_ifs
  · exact AuxNs5889.aux_sym_256 B.closed
  · exact B.steps _ (m.aux_lem_6529 hc (h.lift ϱ.2))

theorem aux_lem_8567 (hd : Disjoint I I') (h : x.AuxNs6217 I') (hc : (x.lift ϱ I').AuxNs423) :
    AuxNs5889 B.aux_sym_2726 (approx B x) := by
  unfold approx
  split_ifs with h0 h1
  · exact AuxNs5889.aux_sym_256 B.closed'
  · exact absurd (h1.aux_lem_21369 h hd) h0
  · exact B.steps' _ (m.aux_lem_6529 hc (h.lift ϱ.2))

open Classical in
theorem dist_le_lem_155 (x : aux_sym_1917 aux_sym_247) :
    dist (approx B x) (B.G (m.F ((if x.AuxNs6217 I then x else .aux_sym_256).lift ϱ I)) ⊞₂
      B.G' (m.F ((if x.AuxNs6217 I then .aux_sym_256 else x).lift ϱ I'))) ≤ 2 * η := by
  have aux_sym_5940 : 0 ≤ η := (dist_nonneg).trans B.small
  unfold approx
  by_cases h0 : x = .aux_sym_256
  ·
    subst h0
    simp only [ite_self, m.eq_of_nnreal_finset_lem_11]
    have := aux_sym_10020.dist_lem_19 (0 : B.N.F) 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [aux_sym_10020.aux_sym_4274, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    exact this.trans ((add_le_add B.small B.aux_sym_6681).trans_eq (two_mul η).symm)
  · by_cases h : x.AuxNs6217 I
    · simp only [h0, h, ite_false, ite_true, m.eq_of_nnreal_finset_lem_11, aux_sym_10020.dist_eq_lem_127]
      linarith [B.aux_sym_6681]
    · simp only [h0, h, ite_false, m.eq_of_nnreal_finset_lem_11, aux_sym_10020.aux_sym_7494 (B.G _), aux_sym_10020.dist_eq_lem_127]
      linarith [B.small]

theorem AuxNs424.tendsto_nhds_lem {J : auxDef_6965 aux_sym_247} (aux_sym_5952 : m.AuxNs424 J) (hd : Disjoint I I')
    (B : ∀ n : ℕ, MatrixNnrealCardStruct (m.aux_sym_4681 I) (m.aux_sym_4681 I') (m.top I) (m.top I') n (1 / (n + 1)))
    {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 aux_sym_247 ρ κ)
    (hs : s.AuxNs91 fun x => x.AuxNs6217 I ∨ x.AuxNs6217 I') :
    Tendsto (fun n => integralCardDef (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨hx, aux_sym_6589⟩ := hs
  let y : κ → aux_sym_1917 aux_sym_247 := fun i => if (s.x i).AuxNs6217 I then s.x i else .aux_sym_256
  let y' : κ → aux_sym_1917 aux_sym_247 := fun i => if (s.x i).AuxNs6217 I then .aux_sym_256 else s.x i
  have hy : ∀ i, (y i).AuxNs6217 I := fun i => by
    by_cases h : (s.x i).AuxNs6217 I <;> simp [y, h, aux_sym_1917.aux_lem_14245]
  have hy' : ∀ i, (y' i).AuxNs6217 I' := fun i => by
    by_cases h : (s.x i).AuxNs6217 I <;> simp [y', h, aux_sym_1917.aux_lem_14245, (hx i).resolve_left]
  have hsum : ∀ i, (y i).add (y' i) = s.x i := fun i => by
    by_cases h : (s.x i).AuxNs6217 I <;> simp [y, y', h, aux_sym_1917.aux_sym_627, aux_sym_1917.add_comm' aux_sym_1917.aux_sym_256]
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_all.2 fun i => (hy i).eventually_filter_lem_13).and
    ((eventually_all.2 fun i => (hy' i).eventually_filter_lem_13).and (eventually_ge_atTop 0)))
  have h₀ := (ha a le_rfl).2.2
  have ch := fun ϱ h => (ha ϱ h).1
  have ch' := fun ϱ h => (ha ϱ h).2.1
  have lim : Tendsto (fun ϱ => m.finsetDef_256 s.v y y' s.β I I' ϱ ϱ) atTop (𝓝 (J s)) := by
    refine (aux_sym_5952 s (I ∪ I') ⟨fun i => (hx i).elim (⟨I, ·⟩) (⟨I', ·⟩), aux_sym_6589⟩ fun i => (hx i).elim
      (·.aux_lem_256 Finset.subset_union_left) (·.aux_lem_256 Finset.subset_union_right)).congr' ?_
    filter_upwards [eventually_ge_atTop a] with ϱ h_step_2350
    rw [aux_lem_13830 m s.β hd hy hy' h₀ ch ch' h_step_2350]
    simp only [hsum]
  have err (n : ℕ) : |integralCardDef (approx (B n)) s - aux_sym_1282 s.v (fun i =>
      (B n).G (m.F ((y i).lift (n : ℝ≥0) I)) ⊞₂ (B n).G' (m.F ((y' i).lift (n : ℝ≥0) I'))) s.β|
      ≤ Fintype.card κ * (2 * (1 / ((n : ℝ) + 1))) := by
    rw [aux_eq_lem_11755]
    refine (dist_sum_le_lem_12 (B n).mass aux_sym_6589 _ _ s.β).trans
      ((Finset.sum_le_sum fun i _ => dist_le_lem_155 (B n) (s.x i)).trans ?_)
    simp
  have e : Tendsto (fun n : ℕ => (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * Fintype.card ρ + 2 * Fintype.card κ : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => J s - (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
    (h := fun n : ℕ => m.finsetDef_256 s.v y y' s.β I I' ((n : ℝ≥0) : ℝ) ((n : ℝ≥0) : ℝ) +
      (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
    (by simpa using tendsto_const_nhds.sub e)
    (by simpa [Function.comp_def] using (lim.comp tendsto_natCast_atTop_atTop).add e) ?_ ?_ <;>
  · filter_upwards [eventually_ge_atTop ⌈a⌉₊] with n hn
    have b := card_mem_of_tendsto_nhds_lem m s.β aux_sym_6589 hd hy hy' h₀ ch ch' lim (by simpa using Nat.ceil_le.1 hn) (B n)
    have c := abs_le.1 (err n)
    linarith [b.1, b.2, c.1, c.2]

end AuxNs6375
end aux_sym_4249
