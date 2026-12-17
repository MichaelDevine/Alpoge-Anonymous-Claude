module
public import Proofs.Submodule.SubmodulePrimeFilterDefs
public import Proofs.Measure.MeasureMatrixZmod2
public import Proofs.General.NnrealEq

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256

theorem Cone.aux_lem_24856 {L : Type} [aux_sym_7861 L] (gen : Set (aux_sym_6440 L)) : AuxNs5943 {y | Cone gen y} :=
  ⟨.zero, fun c _ hy => .smul c hy, fun _ hy _ hy' => .box hy hy'⟩

theorem Cone.aux_sym_208 {L : Type} [aux_sym_7861 L] {gen 𝒦 : Set (aux_sym_6440 L)} (h : AuxNs5943 𝒦) (sub : gen ⊆ 𝒦) {y : aux_sym_6440 L}
    (hy : Cone gen y) : y ∈ 𝒦 := by
  induction hy with
  | gen hy => exact sub hy
  | zero => exact h.zero
  | box _ _ ih ih' => exact h.box _ ih _ ih'
  | smul c _ ih => exact h.smul c _ ih

variable {p m : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} (S : aux_sym_10109 D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} {g : aux_sym_2902 p m} {d : ℕ}

def AuxNs1035 (g : aux_sym_2902 p m) (d : ℕ) : Prop := aux_sym_3399 g d = aux_sym_3399 1 d ∧ (aux_decl_431 g fun _ : Fin d => m + 1) = low p m d

theorem eventually_filter_lem_23 (g : aux_sym_2902 p m) : ∀ᶠ d in atTop, AuxNs1035 g d := (eventually_filter_eq_lem_36 g).mono fun _ h => h.2

theorem AuxNs1035.aux_le_lem_1743 (aux_sym_1480 : AuxNs1035 g d) (l : Fin d) {j : ℕ} (hj : j ≤ m + 1) : aux_decl_292 (aux_sym_1256.aux_sym_53 g l) j ≤ low p m d :=
  aux_sym_1480.2 ▸ (aux_lem_19853 _ hj).trans (le_iSup (fun l : Fin d => aux_decl_292 (aux_sym_1256.aux_sym_53 g l) (m + 1)) l)

omit [Fact p.Prime] in
theorem AuxNs1035.aux_mem_lem_1871 (aux_sym_1480 : AuxNs1035 g d) {l : ℕ} (hl : d ≤ l) : aux_sym_253 l ∈ aux_sym_3399 g d :=
  aux_sym_1480.1 ▸ Submodule.subset_span ⟨l, hl, rfl⟩

namespace aux_sym_10109

def aux_sym_5969 (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p m) (d : ℕ) : Set W.M.F :=
  {x | Cone {y | ∃ (l : Fin d) (j : ℕ), j ≤ m + 1 ∧ y = S.G γ (m + 1) j (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l))} x}

def aux_sym_4531 (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p m) (d : ℕ) : Set W.M.F :=
  {y | ∃ z ∈ S.aux_sym_5969 γ ι g d, ∃ b : ℝ≥0, y = z ⊞₂ b • S.finsetDef_187 γ lam ι m d}

variable [W.IsDense] (ok : AuxNs149 p γ lam)
include ok

theorem aux_mem_lem_2772 {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) : S.aux_sym_10777 γ ι (aux_decl_431 g j) ∈ S.aux_sym_5969 γ ι g d := by
  rw [S.aux_eq_lem_9565 ok.pf hj]
  exact (Cone.aux_lem_24856 _).aux_sym_4518 fun l _ => .gen ⟨l, j l, hj l, rfl⟩

theorem aux_lem_883 : AuxNs938 (S.aux_sym_5969 γ ι g d) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.eq_zero_of_zmod_lem_25 (aux_lem_18355 (ι := ι) g d)
  refine flat.aux_decl_843 (Cone.aux_lem_24856 _) fun x hx => Cone.aux_sym_208 flat.aux_lem_24856 ?_ hx
  rintro _ ⟨l, j, hj, rfl⟩
  exact mem l _ (.gen (.inl ⟨γ, j, ok.pf, hj, rfl⟩))

theorem aux_lem_9046 {z : W.M.F} (hz : z ∈ S.aux_sym_5969 γ ι g d) : AuxNs285 z := by
  obtain ⟨a, rfl⟩ := S.aux_eq_lem_1434 ok.pf (aux_lem_18355 (ι := ι) g d) hz
  exact S.of_nnreal_lem_408 ok.pf (aux_lem_18355 g d) a

theorem aux_lem_8893 (aux_sym_1480 : AuxNs1035 g d) {z : W.M.F} (hz : z ∈ S.aux_sym_5969 γ ι g d) :
    aux_sym_6440.AuxNs5301 (S.aux_sym_10777 γ ι (low p m d)) (S.finsetDef_187 γ lam ι m d) z := by
  have o := (S.aux_lem_12406 (ι := ι) ok m d).1
  refine Cone.aux_sym_208 (𝒦 := {z | aux_sym_6440.AuxNs5301 (S.aux_sym_10777 γ ι (low p m d)) (S.finsetDef_187 γ lam ι m d) z})
    ⟨o.aux_iff_lem_232.2 (aux_lem_28813 _ _), fun c _ hx => o.aux_sym_5039 hx c, fun _ hx _ hy => o.aux_lem_29127 hx hy⟩ ?_ hz
  rintro _ ⟨l, j, hj, rfl⟩
  rw [← S.aux_eq_lem_15536 ok.pf (aux_lem_20529 g l) hj]
  exact S.aux_lem_19596 ok (aux_sym_1480.aux_le_lem_1743 l hj)

theorem aux_lem_7489 (aux_sym_1480 : AuxNs1035 g d) : AuxNs938 (S.aux_sym_4531 γ lam ι g d) :=
  have o := (S.aux_lem_12406 (ι := ι) ok m d).1.symm
  (S.aux_lem_883 ok).shift o fun _ hz => o.aux_iff_lem_232.1 (S.aux_lem_8893 ok aux_sym_1480 hz).symm

theorem aux_lem_11911 (aux_sym_1480 : AuxNs1035 g d) {y : W.M.F} (hy : y ∈ S.aux_sym_4531 γ lam ι g d) : AuxNs285 y := by
  obtain ⟨z, hz, b, rfl⟩ := hy
  have top : S.aux_sym_10777 γ ι (low p m d) ∈ S.aux_sym_5969 γ ι g d := aux_sym_1480.2 ▸ S.aux_mem_lem_2772 ok fun _ => le_rfl
  exact of_nnreal_lem_140 (S.aux_lem_12406 ok m d).1 (S.aux_lem_8893 ok aux_sym_1480 hz)
    (fun a c => S.aux_lem_9046 (ι := ι) (g := g) (d := d) ok (.box (.smul a hz) (.smul c top))) b

theorem eventually_filter_mem_lem_16 {N : aux_sym_10453 p m} (h : AuxStruct11 g N) : ∀ᶠ d in atTop, S.aux_sym_10683 γ lam ι N ∈ S.aux_sym_4531 γ lam ι g d := by
  obtain ⟨d₀, j, hj, e⟩ := h
  filter_upwards [eventually_filter_lem_23 g, eventually_ge_atTop d₀] with d aux_sym_1480 hd
  have bound : ∀ c ≤ m + 1, ∀ l : Fin d, (if hl : (l : ℕ) < d₀ then j ⟨l, hl⟩ else c) ≤ m + 1 := fun c hc l => by
    split_ifs
    exacts [hj _, hc]
  rcases e with rfl | rfl
  · refine ⟨_, S.aux_mem_lem_2772 ok (bound 0 (Nat.zero_le _)), 0, ?_⟩
    rw [S.aux_eq_lem_9022 (aux_lem_22331 g j), ← aux_lt_lem_518 hd, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274]
  · refine ⟨_, S.aux_mem_lem_2772 ok (bound _ le_rfl), 1, ?_⟩
    rw [aux_lt_lem_415 hd, S.aux_eq_lem_11996 ok fun l hl => Submodule.mem_sup_right (aux_sym_1480.aux_mem_lem_1871 hl), ← aux_sym_1480.2,
      aux_eq_lem_9025 (bound _ le_rfl), one_smul]

theorem eventually_filter_mem_lem_11 {y : W.M.F} (h : Cone (S.aux_sym_10683 γ lam ι '' {N | AuxStruct11 g N}) y) :
    ∀ᶠ d in atTop, y ∈ S.aux_sym_4531 γ lam ι g d := by
  have flat := (eventually_filter_lem_23 g).mono fun d aux_sym_1480 => S.aux_lem_7489 (ι := ι) ok aux_sym_1480
  induction h with
  | gen hy =>
    obtain ⟨N, hN, rfl⟩ := hy
    exact S.eventually_filter_mem_lem_16 ok hN
  | zero => exact flat.mono fun _ h => h.zero
  | box _ _ ih ih' => filter_upwards [flat, ih, ih'] with d h hy hy' using h.box _ hy _ hy'
  | smul c _ ih => filter_upwards [flat, ih] with d h hy using h.smul c _ hy

end aux_sym_10109
end aux_sym_4249.AuxNs4096
