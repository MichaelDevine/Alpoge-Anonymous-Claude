module

public import Proofs.Measure.MeasurableMeasureMvpolyLe2
public import Proofs.Finset.FinsetCardSumLe4
import Proofs.Matrix.MatrixEnnrealEqZero

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs5547
open aux_sym_3844 AuxStruct26

section Cube
variable {B : Type} [Fintype B]
def aux_sym_8728 (B : Type) (x y : ℝ) : Set (B → ℝ) := Set.pi Set.univ fun _ => Set.Icc x y

omit [Fintype B] in
theorem aux_lem_8027 {x y : ℝ} {v : B → ℝ} : v ∈ aux_sym_8728 B x y ↔ ∀ β, x ≤ v β ∧ v β ≤ y := by
  simp only [aux_sym_8728, Set.mem_univ_pi, Set.mem_Icc]

theorem measurable_lem_138 (x y : ℝ) : MeasurableSet (aux_sym_8728 B x y) := .univ_pi fun _ => measurableSet_Icc

theorem measure_card_eq_lem {x y : ℝ} (h : x ≤ y) : volume.real (aux_sym_8728 B x y) = (y - x) ^ Fintype.card B := by
  rw [aux_sym_8728, Set.pi_univ_Icc, measureReal_def, Real.volume_Icc_pi_toReal (fun _ => h), Finset.prod_const,
    Finset.card_univ]
end Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : AuxNs2746 dep)

abbrev aux_sym_5647 (β : aux_sym_9450.aux_sym_384 dep) : ℝ := (S.p : ℝ) ^ β.1.2

theorem aux_le_lem_7990 (β : aux_sym_9450.aux_sym_384 dep) : 1 ≤ aux_sym_5647 S β :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)

theorem aux_le_lem_85 : 100 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε + 100 * S.P.ε ≤ 1 := by linarith [S.ok.aux_sym_4997]

theorem card_le_lem_135 : 0 ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le

theorem aux_sym_4997 : S.P.ε ≤ 1 / 100 := by linarith [aux_le_lem_85 S, card_le_lem_135 S]

theorem aux_le_lem_4334 : 100 * S.P.Δ ≤ S.P.N := by
  have := mul_le_mul_of_nonneg_right (aux_sym_4997 S) S.aux_sym_2120.le
  linarith [S.ok.aux_sym_4008]

theorem aux_le_lem_6256 {t d : aux_sym_9450.aux_sym_384 dep → ℕ} (h : d ∈ S.aux_sym_13 t) (β : aux_sym_9450.aux_sym_384 dep) :
    t β / aux_sym_5647 S β ≤ S.aux_sym_8177 d β ∧ S.aux_sym_8177 d β < t β / aux_sym_5647 S β + 1 := by
  obtain ⟨low, high⟩ := S.aux_lem_3956.1 h β
  refine ⟨low, high.trans_le ?_⟩
  rw [add_div]
  exact add_le_add le_rfl ((div_le_one (one_pos.trans_le (aux_le_lem_7990 S β))).2 (aux_le_lem_7990 S β))

def auxDef_1928 (a : ℝ) : Set (aux_sym_9450.aux_sym_384 dep → ℕ) := ⋃ t ∈ aux_decl_89 (aux_sym_5647 S) a S.P.Δ, S.aux_sym_13 t

variable {S} {a : ℝ}

theorem aux_iff_lem_329 {d : aux_sym_9450.aux_sym_384 dep → ℕ} : d ∈ auxDef_1928 S a ↔ ∀ β, ∃ t : ℕ, d β / S.p ^ S.aux_sym_4684 = t ∧
    a ≤ t / (S.p : ℝ) ^ β.1.2 ∧ t / (S.p : ℝ) ^ β.1.2 < a + S.P.Δ := by
  simp only [auxDef_1928, Set.mem_iUnion, aux_iff_lem_15 (aux_le_lem_7990 S), exists_prop]
  exact ⟨fun ⟨t, ht, hd⟩ β => ⟨t β, hd β, ht β⟩, fun h => by
    choose t ht using h
    exact ⟨t, fun β => (ht β).2, fun β => (ht β).1⟩⟩

theorem aux_le_lem_9879 {d : aux_sym_9450.aux_sym_384 dep → ℕ} (h : d ∈ auxDef_1928 S a) (β : aux_sym_9450.aux_sym_384 dep) :
    a ≤ S.aux_sym_8177 d β ∧ S.aux_sym_8177 d β < a + S.P.Δ + 1 := by
  simp only [auxDef_1928, Set.mem_iUnion, aux_iff_lem_15 (aux_le_lem_7990 S), exists_prop] at h
  obtain ⟨t, ht, hd⟩ := h
  have aux_sym_3679 := aux_le_lem_6256 S hd β
  constructor <;> linarith [(ht β).1, (ht β).2]

theorem aux_mem_lem_62 {d : aux_sym_9450.aux_sym_384 dep → ℕ} (h : ∀ β, a + 1 ≤ S.aux_sym_8177 d β ∧ S.aux_sym_8177 d β < a + S.P.Δ) :
    d ∈ auxDef_1928 S a := by
  have own : d ∈ S.aux_sym_13 fun β => d β / S.p ^ S.aux_sym_4684 := fun _ => rfl
  refine aux_iff_lem_329.2 fun β => ⟨_, rfl, ?_⟩
  have aux_sym_3679 := aux_le_lem_6256 S own β
  constructor <;> linarith [(h β).1, (h β).2]

theorem sum_eq_lem_394 {Z : S.m.N.Sub Unit} (h : S.m.a.G.AuxNs427 Z) :
    aux_sym_6360 (Z ⊓ S.m.a.G.aux_sym_60 (auxDef_1928 S a)) = ∑ t ∈ aux_decl_89 (aux_sym_5647 S) a S.P.Δ, aux_sym_6360 (Z ⊓ S.aux_decl_164 t) :=
  h.i_union_sum_eq_of_finset_lem _ _ fun _ _ _ _ aux_sym_8036 => Set.disjoint_left.2 fun _ hd hd' =>
    aux_sym_8036 (funext fun β => (hd β).symm.trans (hd' β))

theorem aux_eq_lem_9703 {E : Set (AuxNs34 (aux_sym_9450.aux_sym_384 dep))} (hE : MeasurableSet E) :
    aux_sym_6360 (S.X.C.cell E) = (aux_sym_8265 (aux_sym_10603 dep) S.κ).real E := by
  rw [← S.X.law, ← S.X.C.measurable_fld_7 E hE, aux_eq_lem_4150]

theorem aux_le_lem_10280 : S.m.a.G.aux_sym_60 (auxDef_1928 S a) ≤
    S.m.lift (S.X.C.cell (S.P.auxDef_7819 (aux_sym_8728 _ (a - 2) (a + S.P.Δ + 3)))) := by
  refine S.m.a.G.aux_lem_490 fun d hd => (S.m.aux_sym_4615 d).trans (S.m.mono ?_)
  refine S.X.C.aux_le_lem_9417 (S.P.measurable_lem_13.inter ?_) (S.P.measurable_lem_144 (measurable_lem_138 _ _))
    (LE.le.eventuallySubset fun ω hω => ⟨hω.1.1, aux_lem_8027.2 fun β => ?_⟩)
  · rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le
      (((measurable_pi_apply β).comp S.P.measurable_lem_156).sub_const _).abs measurable_const
  · have aux_sym_3679 := abs_le.1 (hω.2 β)
    have h_step_38703 := aux_le_lem_9879 hd β
    constructor <;> linarith

theorem aux_le_lem_6483 : S.m.lift (S.X.C.cell (S.P.auxDef_7819 (aux_sym_8728 _ (a + 3) (a + S.P.Δ - 3)))) ≤
    S.m.a.G.aux_sym_60 (auxDef_1928 S a) := by
  refine (S.m.aux_sym_10040 _ (S.P.measurable_lem_144 (measurable_lem_138 _ _))).trans (S.m.a.G.aux_le_lem_365 ?_)
  rintro d ⟨ω, hω, hd⟩ -
  refine aux_mem_lem_62 fun β => ?_
  have aux_sym_3679 := abs_le.1 (hd β)
  have h_step_24361 := aux_lem_8027.1 hω.1.2 β
  constructor <;> linarith

theorem aux_subset_lem_73 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    S.P.auxDef_7819 (aux_sym_8728 (aux_sym_9450.aux_sym_384 dep) (a + 3) (a + S.P.Δ - 3)) ⊆ S.P.aux_sym_7723 := by
  refine fun ω hω => ⟨hω.1, fun β => ?_⟩
  have level := hω.1 β
  have h_step_24361 := aux_lem_8027.1 hω.2 β
  simp only [aux_sym_5591.y, aux_sym_4028] at level h_step_24361
  constructor <;> linarith [S.aux_le_lem_3918, S.ok.fld_1518, S.aux_sym_2120]

theorem aux_le_lem_4809 {E : Set (AuxNs34 (aux_sym_9450.aux_sym_384 dep))} (hE : MeasurableSet E) (h : E ⊆ S.P.aux_sym_7723) :
    (aux_sym_8265 (aux_sym_10603 dep) S.κ).real E ≤ aux_sym_6360 (S.m.lift (S.X.C.cell E)) := by
  have aux_sym_6128 : E ∩ S.P.aux_sym_2331 = E := Set.inter_eq_left.2 fun ω hω β => ⟨((h hω).1 β).1, ((h hω).2 β).1⟩
  have h_step_26034 : E ∩ (S.P.aux_sym_2331 \ S.P.aux_sym_7723) = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 (h hω.1)
  have := S.m.fld_1967 (S.X.C.cell E)
  rwa [AuxStruct92.M, AuxStruct92.AuxNs187, ← S.X.C.measurable_fld_2 _ _ hE S.P.measurable_lem_72,
    ← S.X.C.measurable_fld_2 _ _ hE (S.P.measurable_lem_72.diff S.P.measurable_lem_13), aux_sym_6128, h_step_26034, S.X.C.aux_eq_lem_8136, aux_eq_zero_lem_1398,
    sub_zero, aux_eq_lem_9703 hE] at this

theorem card_le_lem_236 {E : Set (AuxNs34 (aux_sym_9450.aux_sym_384 dep))} (hE : MeasurableSet E) : aux_sym_6360 (S.m.lift (S.X.C.cell E)) ≤
    (aux_sym_8265 (aux_sym_10603 dep) S.κ).real E + S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep)) := by
  have h₁ := S.m.aux_sym_5371 (S.X.C.cell E)
  have h₂ : aux_sym_6360 (S.X.C.cell E ⊓ S.X.M S.P) ≤ aux_sym_6360 (S.X.C.cell E) := aux_le_lem_1915 inf_le_left
  linarith [aux_le_lem_9167 (S.X.C.cell E ⊓ S.X.AuxNs187 S.P), aux_eq_lem_9703 (S := S) hE]

theorem card_le_lem_151 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) : aux_sym_6360 (S.m.a.G.aux_sym_60 (auxDef_1928 S a)) ≤
    (1 + (13 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep)) := by
  have hΔ := S.aux_le_lem_3918
  have hb := aux_le_lem_85 S
  have hb₀ := card_le_lem_135 S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.measurable_fld_6 (aux_sym_8728 _ (a - 2) (a + S.P.Δ + 3)) (measurable_lem_138 _ _) fun x hx β => by
    constructor <;> linarith [(aux_lem_8027.1 hx β).1, (aux_lem_8027.1 hx β).2, aux_le_lem_4334 S])).2
  have side : (S.P.Δ + 5) ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) ≤ _ :=
    aux_le_lem_33 (ε := S.P.ε) (by linarith) (by norm_num) hε.le (by linarith [S.ok.aux_sym_7269]) (by linarith)
  rw [measure_card_eq_lem (by linarith), show a + S.P.Δ + 3 - (a - 2) = S.P.Δ + 5 by ring] at flat
  have len := (aux_le_lem_1915 (aux_le_lem_10280 (a := a))).trans (card_le_lem_236 (S.P.measurable_lem_144 (measurable_lem_138 _ _)))
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 + 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε by linarith)
  have h₂ : (1 + 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε) * (1 + 2 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε) + S.P.ε ^ 2 ≤
      1 + (13 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + 1) * S.P.ε := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]

theorem card_le_lem_346 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    (1 - (13 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep)) ≤
      aux_sym_6360 (S.m.a.G.aux_sym_60 (auxDef_1928 S a)) := by
  have hΔ := S.aux_le_lem_3918
  have hb := aux_le_lem_85 S
  have hb₀ := card_le_lem_135 S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.measurable_fld_6 (aux_sym_8728 _ (a + 3) (a + S.P.Δ - 3)) (measurable_lem_138 _ _) fun x hx β => by
    constructor <;> linarith [(aux_lem_8027.1 hx β).1, (aux_lem_8027.1 hx β).2, aux_le_lem_4334 S])).1
  have side : _ ≤ (S.P.Δ - 6) ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) :=
    aux_le_lem_7047 (ε := S.P.ε) _ (by linarith) (by linarith) (by linarith [S.ok.aux_sym_7269])
  rw [measure_card_eq_lem (by linarith), show a + S.P.Δ - 3 - (a + 3) = S.P.Δ - 6 by ring] at flat
  have len := (aux_le_lem_4809 (S.P.measurable_lem_144 (measurable_lem_138 _ _)) (aux_subset_lem_73 ha ha')).trans
    (aux_le_lem_1915 aux_le_lem_6483)
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 - 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε by linarith)
  have h₂ : 1 - (13 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + 1) * S.P.ε ≤
      (1 - 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε) * (1 - Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs5547
