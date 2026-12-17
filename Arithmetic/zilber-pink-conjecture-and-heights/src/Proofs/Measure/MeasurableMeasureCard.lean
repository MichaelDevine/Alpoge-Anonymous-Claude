module

public import Proofs.Measure.MeasurableMeasureMvpolyLe5
public import Proofs.Finset.FinsetCardSumLe26
import Proofs.Matrix.MatrixEnnrealEqZero2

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
theorem aux_lem_8027 {x y : ℝ} {v : B → ℝ} : v ∈ aux_sym_8728 B x y ↔ ∀ β, x ≤ v β ∧ v β ≤ y :=
  Set.mem_univ_pi.trans <| forall_congr' fun _ => Set.mem_Icc

theorem measurable_lem_138 (x y : ℝ) : MeasurableSet (aux_sym_8728 B x y) :=
  .univ_pi fun _ => measurableSet_Icc

theorem measure_card_eq_lem {x y : ℝ} (h : x ≤ y) : volume.real (aux_sym_8728 B x y) = (y - x) ^ Fintype.card B := by
  simp [aux_sym_8728, measureReal_def, Set.pi_univ_Icc, Real.volume_Icc_pi_toReal fun _ => h]
end Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : AuxNs2746 dep)

abbrev aux_sym_5647 (β : aux_sym_9450.aux_sym_384 dep) : ℝ := (S.p : ℝ) ^ β.1.2

theorem aux_le_lem_7990 (β : aux_sym_9450.aux_sym_384 dep) : 1 ≤ aux_sym_5647 S β :=
  one_le_pow₀ (by exact_mod_cast S.hp.out.one_lt.le)

theorem aux_le_lem_85 : 100 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε + 100 * S.P.ε ≤ 1 := by
  linarith [S.ok.aux_sym_4997]

theorem card_le_lem_135 : 0 ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε := by
  have := S.ok.ε_pos; positivity

theorem aux_sym_4997 : S.P.ε ≤ 1 / 100 := by
  linarith [aux_le_lem_85 S, card_le_lem_135 S]

theorem aux_le_lem_4334 : 100 * S.P.Δ ≤ S.P.N := by
  nlinarith [aux_sym_4997 S, S.aux_sym_2120, S.ok.aux_sym_4008]

theorem aux_le_lem_6256 {t d : aux_sym_9450.aux_sym_384 dep → ℕ} (h : d ∈ S.aux_sym_13 t) (β : aux_sym_9450.aux_sym_384 dep) :
    t β / aux_sym_5647 S β ≤ S.aux_sym_8177 d β ∧ S.aux_sym_8177 d β < t β / aux_sym_5647 S β + 1 := by
  obtain ⟨h₁, h₂⟩ := S.aux_lem_3956.1 h β
  refine ⟨h₁, h₂.trans_le ?_⟩
  rw [add_div]
  gcongr
  exact div_le_one_of_le₀ (aux_le_lem_7990 S β) (by positivity)

def auxDef_1928 (a : ℝ) : Set (aux_sym_9450.aux_sym_384 dep → ℕ) := ⋃ t ∈ aux_decl_89 (aux_sym_5647 S) a S.P.Δ, S.aux_sym_13 t

variable {S} {a : ℝ}

theorem aux_le_lem_9879 {d : aux_sym_9450.aux_sym_384 dep → ℕ} (h : d ∈ auxDef_1928 S a)
    (β : aux_sym_9450.aux_sym_384 dep) :
    a ≤ S.aux_sym_8177 d β ∧ S.aux_sym_8177 d β < a + S.P.Δ + 1 := by
  obtain ⟨t, ht, hd⟩ := Set.mem_iUnion₂.1 h
  have := (aux_iff_lem_15 (aux_le_lem_7990 S)).1 ht β
  have := aux_le_lem_6256 S hd β
  constructor <;> linarith

theorem aux_mem_lem_62 {d : aux_sym_9450.aux_sym_384 dep → ℕ}
    (h : ∀ β, a + 1 ≤ S.aux_sym_8177 d β ∧ S.aux_sym_8177 d β < a + S.P.Δ) :
    d ∈ auxDef_1928 S a := by
  have own : d ∈ S.aux_sym_13 fun β => d β / S.p ^ S.aux_sym_4684 := fun _ => rfl
  refine Set.mem_iUnion₂.2 ⟨_, (aux_iff_lem_15 (aux_le_lem_7990 S)).2 fun β => ?_, own⟩
  have := aux_le_lem_6256 S own β
  have := h β
  constructor <;> linarith

theorem sum_eq_lem_394 {Z : S.m.N.Sub Unit} (h : S.m.a.G.AuxNs427 Z) :
    aux_sym_6360 (Z ⊓ S.m.a.G.aux_sym_60 (auxDef_1928 S a)) = ∑ t ∈ aux_decl_89 (aux_sym_5647 S) a S.P.Δ, aux_sym_6360 (Z ⊓ S.aux_decl_164 t) :=
  h.i_union_sum_eq_of_finset_lem _ _ fun _ _ _ _ ne => Set.disjoint_left.2 fun _ h₁ h₂ =>
    ne <| funext fun β => (h₁ β).symm.trans (h₂ β)

theorem aux_eq_lem_9703 {E : Set (AuxNs34 (aux_sym_9450.aux_sym_384 dep))} (hE : MeasurableSet E) :
    aux_sym_6360 (S.X.C.cell E) = (aux_sym_8265 (aux_sym_10603 dep) S.κ).real E := by
  rw [← S.X.law, ← S.X.C.measurable_fld_7 E hE, aux_eq_lem_4150]

theorem aux_le_lem_10280 : S.m.a.G.aux_sym_60 (auxDef_1928 S a) ≤
    S.m.lift (S.X.C.cell (S.P.auxDef_7819 (aux_sym_8728 _ (a - 2) (a + S.P.Δ + 3)))) := by
  refine S.m.a.G.aux_lem_490 fun d hd => (S.m.aux_sym_4615 d).trans <| S.m.mono <| S.X.C.aux_le_lem_9417 ?_
    (S.P.measurable_lem_144 (measurable_lem_138 _ _)) <| LE.le.eventuallySubset fun ω hω =>
      ⟨hω.1.1, aux_lem_8027.2 fun β => ?_⟩
  · simp only [Set.ofPred_forall]
    exact S.P.measurable_lem_13.inter <| .iInter fun β => measurableSet_le
      (((measurable_pi_apply β).comp S.P.measurable_lem_156).sub_const _).abs measurable_const
  · have := abs_le.1 (hω.2 β)
    have := aux_le_lem_9879 hd β
    constructor <;> linarith

theorem aux_le_lem_6483 : S.m.lift (S.X.C.cell (S.P.auxDef_7819 (aux_sym_8728 _ (a + 3) (a + S.P.Δ - 3)))) ≤
    S.m.a.G.aux_sym_60 (auxDef_1928 S a) := by
  refine (S.m.aux_sym_10040 _ (S.P.measurable_lem_144 (measurable_lem_138 _ _))).trans <|
    S.m.a.G.aux_le_lem_365 fun d ⟨ω, hω, hd⟩ _ => aux_mem_lem_62 fun β => ?_
  have := abs_le.1 (hd β)
  have := aux_lem_8027.1 hω.1.2 β
  constructor <;> linarith

theorem aux_subset_lem_73 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    S.P.auxDef_7819 (aux_sym_8728 (aux_sym_9450.aux_sym_384 dep) (a + 3) (a + S.P.Δ - 3)) ⊆ S.P.aux_sym_7723 := by
  refine fun ω hω => ⟨hω.1, fun β => ?_⟩
  have := hω.1 β
  have := aux_lem_8027.1 hω.2 β
  simp only [aux_sym_5591.y, aux_sym_4028] at *
  constructor <;> linarith [S.aux_le_lem_3918, S.ok.fld_1518, S.aux_sym_2120]

theorem aux_le_lem_4809 {E : Set (AuxNs34 (aux_sym_9450.aux_sym_384 dep))} (hE : MeasurableSet E)
    (h : E ⊆ S.P.aux_sym_7723) :
    (aux_sym_8265 (aux_sym_10603 dep) S.κ).real E ≤ aux_sym_6360 (S.m.lift (S.X.C.cell E)) := by
  have := S.m.fld_1967 (S.X.C.cell E)
  rwa [AuxStruct92.M, AuxStruct92.AuxNs187, ← S.X.C.measurable_fld_2 _ _ hE S.P.measurable_lem_72,
    ← S.X.C.measurable_fld_2 _ _ hE (S.P.measurable_lem_72.diff S.P.measurable_lem_13),
    (Set.inter_eq_left.2 fun ω hω β => ⟨((h hω).1 β).1, ((h hω).2 β).1⟩ : E ∩ S.P.aux_sym_2331 = E),
    (Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 (h hω.1) : E ∩ (S.P.aux_sym_2331 \ S.P.aux_sym_7723) = ∅),
    S.X.C.aux_eq_lem_8136, aux_eq_zero_lem_1398, sub_zero,
    aux_eq_lem_9703 hE] at this

theorem card_le_lem_236 {E : Set (AuxNs34 (aux_sym_9450.aux_sym_384 dep))} (hE : MeasurableSet E) :
    aux_sym_6360 (S.m.lift (S.X.C.cell E)) ≤
      (aux_sym_8265 (aux_sym_10603 dep) S.κ).real E +
        S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep)) := by
  linarith [S.m.aux_sym_5371 (S.X.C.cell E), aux_le_lem_1915 (inf_le_left : S.X.C.cell E ⊓ S.X.M S.P ≤ _),
    aux_le_lem_9167 (S.X.C.cell E ⊓ S.X.AuxNs187 S.P), aux_eq_lem_9703 (S := S) hE]

theorem card_le_lem_151 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    aux_sym_6360 (S.m.a.G.aux_sym_60 (auxDef_1928 S a)) ≤
      (1 + (13 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + 1) * S.P.ε) *
        (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep)) := by
  have := S.aux_le_lem_3918
  have := S.ok.ε_pos
  have hb := aux_le_lem_85 S
  have := card_le_lem_135 S
  have X : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) :=
    mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have flat := (abs_le.1 (S.ok.measurable_fld_6 (aux_sym_8728 _ (a - 2) (a + S.P.Δ + 3)) (measurable_lem_138 _ _)
    fun x hx β => by obtain ⟨h₁, h₂⟩ := aux_lem_8027.1 hx β; constructor <;> linarith [aux_le_lem_4334 S])).2
  rw [measure_card_eq_lem (by linarith), show a + S.P.Δ + 3 - (a - 2) = S.P.Δ + 5 by ring] at flat
  have side := aux_le_lem_33 (Δ := S.P.Δ) (s := 5) (n := Fintype.card (aux_sym_9450.aux_sym_384 dep))
    (by linarith) (by norm_num) S.ok.ε_pos.le (by linarith [S.ok.aux_sym_7269]) (by linarith)
  have len := (aux_le_lem_1915 (aux_le_lem_10280 (a := a))).trans
    (card_le_lem_236 (S.P.measurable_lem_144 (measurable_lem_138 _ _)))
  have key : (1 + 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε) *
      (1 + 2 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε) + S.P.ε ^ 2 ≤
      1 + (13 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + 1) * S.P.ε := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left side (by nlinarith [S.ok.r_pos] :
    0 ≤ S.P.r * (1 + 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε)),
    mul_le_mul_of_nonneg_right key X]

theorem card_le_lem_346 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    (1 - (13 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + 1) * S.P.ε) *
        (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep)) ≤
      aux_sym_6360 (S.m.a.G.aux_sym_60 (auxDef_1928 S a)) := by
  have := S.aux_le_lem_3918
  have := S.ok.ε_pos
  have hb := aux_le_lem_85 S
  have := card_le_lem_135 S
  have X : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) :=
    mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have flat := (abs_le.1 (S.ok.measurable_fld_6 (aux_sym_8728 _ (a + 3) (a + S.P.Δ - 3)) (measurable_lem_138 _ _)
    fun x hx β => by obtain ⟨h₁, h₂⟩ := aux_lem_8027.1 hx β; constructor <;> linarith [aux_le_lem_4334 S])).1
  rw [measure_card_eq_lem (by linarith), show a + S.P.Δ - 3 - (a + 3) = S.P.Δ - 6 by ring] at flat
  have side := aux_le_lem_7047 (Δ := S.P.Δ) (s := 6) (ε := S.P.ε)
    (Fintype.card (aux_sym_9450.aux_sym_384 dep)) (by linarith) (by linarith)
    (by linarith [S.ok.aux_sym_7269])
  have len := (aux_le_lem_4809 (S.P.measurable_lem_144 (measurable_lem_138 _ _))
    (aux_subset_lem_73 ha ha')).trans (aux_le_lem_1915 (aux_le_lem_6483 (a := a)))
  have key : 1 - (13 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + 1) * S.P.ε ≤
      (1 - 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε) *
        (1 - Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left side (by nlinarith [S.ok.r_pos] :
    0 ≤ S.P.r * (1 - 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε)),
    mul_le_mul_of_nonneg_right key X]

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs5547
