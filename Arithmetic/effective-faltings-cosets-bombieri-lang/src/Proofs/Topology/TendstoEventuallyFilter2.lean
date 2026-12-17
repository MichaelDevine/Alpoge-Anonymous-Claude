module

public import Proofs.Topology.TendstoEventuallyNhdsEqZero2
public import Proofs.Matrix.MatrixTendstoEventuallyEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs113

abbrev finsetDef_331 (I : Finset auxDef_9505) : Type := {x : aux_sym_1917 auxDef_9505 // AuxNs2717 I x}
abbrev finsetDef_399 (I : Finset auxDef_9505) : Type := {p : aux_sym_1917 auxDef_9505 × ℝ // AuxNs2717 I p.1 ∧ 0 < aux_sym_9948 I p.1}
abbrev auxDef_200 (I : Finset auxDef_9505) : Type := finsetDef_331 I ⊕ finsetDef_399 I

open Classical in
def auxDef_13900 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) : auxDef_200 I := .inl (if h : AuxNs2717 I x then ⟨x, h⟩ else ⟨aux_sym_1917.aux_sym_256, of_finset_lem_146 I⟩)

open Classical in
def finsetDef_108 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) (b : ℝ) : auxDef_200 I :=
  if h : AuxNs2717 I x ∧ 0 < aux_sym_9948 I x then .inr ⟨(x, b), h⟩ else auxDef_13900 I aux_sym_1917.aux_sym_256

variable {F F' : Flat} {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505}

theorem aux_lem_8967 (hx : AuxNs2717 I x) : auxDef_13900 I x = .inl ⟨x, hx⟩ := by rw [auxDef_13900, dite_eq_left hx]

theorem aux_eq_lem_15993 (hx : AuxNs2717 I x) (hσ : 0 < aux_sym_9948 I x) (b : ℝ) : finsetDef_108 I x b = .inr ⟨(x, b), hx, hσ⟩ :=
  dite_eq_left (And.intro hx hσ)

abbrev AuxNs29 : Type := ℕ × ℕ × ℕ
abbrev aux_decl_300 : Ultrafilter AuxNs29 := aux_decl_214 aux_sym_265 (aux_decl_214 aux_sym_265 aux_sym_265)
abbrev aux_sym_6262 : Ultrafilter (ℕ × AuxNs29) := aux_decl_214 aux_sym_265 aux_decl_300

theorem eventually_filter_lem_18 {p : AuxNs29 → Prop}
    (h : ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (aux_sym_265 : Filter ℕ), p (n, Ξ, j)) : ∀ᶠ σ in (aux_decl_300 : Filter AuxNs29), p σ :=
  eventually_filter_iff_lem_3.2 ((h.filter_mono filter_le_lem).mono fun _ hn => eventually_filter_iff_lem_3.2 (hn.filter_mono filter_le_lem))

theorem eventually_filter_lem_5 {p : ℕ × AuxNs29 → Prop}
    (h : ∀ m, ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (aux_sym_265 : Filter ℕ), p (m, n, Ξ, j)) :
    ∀ᶠ z in (aux_sym_6262 : Filter (ℕ × AuxNs29)), p z :=
  eventually_filter_iff_lem_3.2 (Eventually.of_forall fun m => eventually_filter_lem_18 (h m))

theorem tendsto_lem_3 : Tendsto (fun σ : AuxNs29 => σ.2.2) aux_decl_300 aux_sym_265 :=
  (tendsto_filter_lem_2 aux_sym_265 aux_sym_265).comp (tendsto_filter_lem_2 aux_sym_265 (aux_decl_214 aux_sym_265 aux_sym_265))

theorem tendsto_lem_6 : Tendsto (fun z : ℕ × AuxNs29 => z.2.2.2) aux_sym_6262 aux_sym_265 :=
  tendsto_lem_3.comp (tendsto_filter_lem_2 aux_sym_265 aux_decl_300)

theorem tendsto_filter_lem_6 : Tendsto (fun σ : AuxNs29 => σ.2.2) aux_decl_300 atTop := tendsto_lem_3.mono_right filter_le_lem

theorem tendsto_filter_lem_13 : Tendsto (fun z : ℕ × AuxNs29 => z.2.2.2) aux_sym_6262 atTop :=
  tendsto_lem_6.mono_right filter_le_lem

theorem eventually_filter_le_of_finset_lem (I : Finset auxDef_9505) : ∀ᶠ z in (aux_sym_6262 : Filter (ℕ × AuxNs29)), #I ≤ z.2.2.2 :=
  tendsto_filter_lem_13.eventually (eventually_ge_atTop #I)

theorem aux_mem_lem_2198 (m : ℕ) : (1 / (m + 1) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨Nat.one_div_pos_of_nat, div_le_one_of_le₀ (le_add_of_nonneg_left m.cast_nonneg) (by positivity)⟩

def finsetDef_26 (F : Flat) (I : Finset auxDef_9505) (p : finsetDef_399 I) (σ : AuxNs29) : aux_sym_340 (aux_sym_8238 I σ.2.2) :=
  aux_decl_769 F I p.1.1 p.1.2 (1 / (σ.1 + 1)) σ.2.1 σ.2.2

def aux_sym_425 (F : Flat) (I : Finset auxDef_9505) : auxDef_200 I → ∀ z : ℕ × AuxNs29, aux_sym_340 (aux_sym_8238 I z.2.2.2)
  | .inl y, z => aux_sym_10296 I z.2.2.2 y
  | .inr p, z => aux_sym_9348 (finsetDef_26 F I) p z

def finsetDef_212 (F : Flat) (I : Finset auxDef_9505) (c : auxDef_200 I) (z : ℕ × AuxNs29) : aux_sym_340 (aux_sym_8238 I z.2.2.2) := (aux_sym_425 F I c z).aux_sym_159

theorem aux_eq_lem_4673 (hx : AuxNs2717 I x) (z : ℕ × AuxNs29) : aux_sym_425 F I (auxDef_13900 I x) z = aux_sym_10296 I z.2.2.2 x := by
  rw [aux_lem_8967 hx, aux_sym_425]

theorem aux_lem_11760 (hx : AuxNs2717 I x) (z : ℕ × AuxNs29) : (finsetDef_212 F I (auxDef_13900 I x) z).Eqv (aux_sym_10296 I z.2.2.2 x) := by
  rw [finsetDef_212, aux_eq_lem_4673 hx]
  exact aux_lem_20564

theorem aux_lem_33198 (z : ℕ × AuxNs29) : (aux_sym_425 F I (auxDef_13900 I aux_sym_1917.aux_sym_256) z).AuxNs5089 := by
  rw [aux_eq_lem_4673 (of_finset_lem_146 I)]
  exact aux_lem_11482

theorem aux_lem_1361 (z : ℕ × AuxNs29) : (finsetDef_212 F I (auxDef_13900 I aux_sym_1917.aux_sym_256) z).AuxNs5089 := aux_lem_8492 (aux_lem_33198 z)

theorem aux_eq_lem_9812 (c : auxDef_200 I) (z : ℕ × AuxNs29) : (finsetDef_212 F I c z).aux_sym_159 = aux_sym_425 F I c z := aux_eq_lem_236 _

theorem filter_lem_11 : AuxNs2510 (aux_decl_300 : Filter AuxNs29) (finsetDef_26 F I) := fun p =>
  ⟨3, eventually_filter_lem_18 (Eventually.of_forall fun n => Eventually.of_forall fun Ξ =>
    ((eventually_filter_le_lem_75 (aux_mem_lem_2198 n).1.le Ξ).filter_mono filter_le_lem).mono fun _ hj =>
      hj.trans (by linarith [(aux_mem_lem_2198 n).2]))⟩

theorem filter_lem_24 : AuxNs641 (aux_sym_6262 : Filter (ℕ × AuxNs29)) (aux_sym_425 F I)
  | .inl y => (tendsto_nhds_of_finset_lem_9 I y).comp tendsto_filter_lem_13
  | .inr p => filter_lem_11.aux_sym_10753 p

theorem filter_lem_17 : AuxNs641 (aux_sym_6262 : Filter (ℕ × AuxNs29)) (finsetDef_212 F I) := fun c => by
  simpa only [finsetDef_212, aux_sym_340.aux_eq_lem_6050] using filter_lem_24 c

theorem eventually_filter_le_lem_33 (hF : F.AuxNs5223) (p : finsetDef_399 I) :
    ∀ᶠ z in (aux_sym_6262 : Filter (ℕ × AuxNs29)), (aux_sym_425 F I (.inr p) z).aux_sym_5421 F ≤ 0 :=
  (eventually_filter_le_of_finset_lem I).mono fun z hz => (aux_eq_zero_lem_296 hF (aux_mem_lem_2198 z.1).1.le _ hz).le

theorem eventually_filter_le_lem_62 (hF : F.AuxNs5223) (k : auxDef_200 I) : ∃ y, AuxNs2717 I y ∧ ∀ᶠ z in (aux_sym_6262 : Filter (ℕ × AuxNs29)),
    ∀ u, (aux_sym_352 1 (aux_sym_425 F I k z) u).ex F 1 ≤ (aux_sym_352 1 (aux_sym_10296 I z.2.2.2 y) u).ex F 1 := by
  rcases k with y | p
  · exact ⟨y, y.2, Eventually.of_forall fun _ _ => le_rfl⟩
  · refine ⟨aux_sym_1917.aux_sym_256, of_finset_lem_146 I, (eventually_filter_le_lem_33 hF p).mono fun z hz u => (aux_le_lem_6809 one_pos hz u).trans ?_⟩
    exact (aux_eq_lem_4100 one_pos aux_lem_11482 (aux_lem_25646 u)).ge

theorem eventually_filter_le_lem_15 (hm : AuxNs563 F F') (hF : F.AuxNs5223) (hF' : F'.AuxNs5223) (c k : auxDef_200 I) :
    ∃ B : ℝ, ∀ᶠ z in (aux_sym_6262 : Filter (ℕ × AuxNs29)), (aux_sym_352 1 (aux_sym_425 F I k z) (finsetDef_212 F' I c z)).ex F 1 ≤ B := by
  obtain ⟨y, hy, hk⟩ := eventually_filter_le_lem_62 hF k
  obtain ⟨x, hx, hc⟩ := eventually_filter_le_lem_62 hF' c
  obtain ⟨B, hB⟩ := eventually_filter_le_lem_7 F' hy hx one_pos
  refine ⟨B, ?_⟩
  filter_upwards [hk, hc, tendsto_filter_lem_13.eventually hB] with z hk hc hB
  calc (aux_sym_352 1 (aux_sym_425 F I k z) (finsetDef_212 F' I c z)).ex F 1
      ≤ (aux_sym_352 1 (aux_sym_10296 I z.2.2.2 y) (aux_sym_425 F' I c z).aux_sym_159).ex F 1 := hk _
    _ = (aux_sym_352 1 (aux_sym_425 F' I c z) (aux_sym_10296 I z.2.2.2 y).aux_sym_159).ex F' 1 := aux_eq_lem_9128 hm _ _
    _ ≤ (aux_sym_352 1 (aux_sym_10296 I z.2.2.2 x) (aux_sym_10296 I z.2.2.2 y).aux_sym_159).ex F' 1 := hc _
    _ = (aux_sym_352 1 (aux_sym_10296 I z.2.2.2 x) (aux_sym_10296 I z.2.2.2 y)).ex F' 1 := aux_eq_lem_4100 one_pos (aux_lem_25646 _) aux_lem_20564
    _ ≤ B := hB

abbrev AuxNs1118 (F F' : Flat) (I : Finset auxDef_9505) (r : aux_sym_9784 (auxDef_200 I) (auxDef_200 I)) : Prop :=
  AuxNs1708 F (aux_sym_6262 : Filter (ℕ × AuxNs29)) 1 (finsetDef_212 F' I) (aux_sym_425 F I) r

theorem exists_of_finset_lem_13 (hm : AuxNs563 F F') (hF : F.AuxNs5223) (hF' : F'.AuxNs5223) (I : Finset auxDef_9505) :
    ∃ r, AuxNs1118 F F' I r ∧ r.AuxNs4561 :=
  exists_of_eventually_filter_lem_4 F aux_sym_6262 one_pos _ _ filter_lem_17 filter_lem_24 (eventually_filter_le_lem_15 hm hF hF')

theorem AuxNs1118.aux_sym_159 (hm : AuxNs563 F F') {r : aux_sym_9784 (auxDef_200 I) (auxDef_200 I)} (h : AuxNs1118 F F' I r) :
    AuxNs1118 F' F I r.aux_sym_159 := by
  have h' : AuxNs1708 F' (aux_sym_6262 : Filter (ℕ × AuxNs29)) 1 (finsetDef_212 F I) (fun c z => (finsetDef_212 F' I c z).aux_sym_159) r.aux_sym_159 :=
    AuxNs1708.aux_sym_159 hm @h
  rwa [funext₂ aux_eq_lem_9812] at h'

end aux_sym_4249.AuxNs65.AuxNs113
