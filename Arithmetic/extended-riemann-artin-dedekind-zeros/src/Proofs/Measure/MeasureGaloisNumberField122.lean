module

public import Proofs.Measure.MeasureGaloisNumberField39
public import Proofs.Measure.MeasureGaloisNumberFieldEq91
public import Proofs.Measure.MeasureGaloisNumberFieldEq90
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasurableMeasureGalois7
public import Proofs.Measure.MeasureGaloisNumberFieldLe55
public import Proofs.Measure.MeasureFilterDistNe2
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasurableMeasureIntegrable86
public import Proofs.Measure.MeasureGaloisNumberFieldEq14
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.Galois.GaloisNumberFieldDist3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3961

variable {E : AuxNs3964 L}

theorem aux_lem_28815 {Γ Δ : Type} {Y : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (h : auxDef_10189 Y Z) {y : E.w.W.M.F} (hy : aux_sym_34 Y y) :
    aux_sym_34 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem aux_le_lem_9662 {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ y) (hy : 1 ≤ y) : x ≤ y := by
  by_contra hc
  push_neg at hc
  have h1 : 1 < x := lt_of_le_of_lt hy hc
  nlinarith

theorem aux_le_lem_3726 (x y : E.w.W.M.F) : aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have h := dist_lem_19 x y (0 : E.w.W.M.F) 0
  have h0 : (0 : E.w.W.M.F) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem dist_le_lem_138 (E : AuxNs3964 L) (y x x' : E.w.W.M.F) :
    E.S.b y (E.S.aux_sym_344 x) - 2 * aux_sym_2804 y * dist x.aux_sym_2728 x'.aux_sym_2728 ≤ E.S.b y (E.S.aux_sym_344 x') := by
  have h0 : E.S.aux_sym_195.aux_sym_10069 (E.S.aux_sym_195.aux_sym_344 x) = 0 := (E.S.aux_sym_195.dist_nnreal_eq_zero_lem x x).2.1
  have h_step_51736 : E.S.aux_sym_195.aux_sym_10069 (E.S.aux_sym_195.aux_sym_344 x') = 0 := (E.S.aux_sym_195.dist_nnreal_eq_zero_lem x' x').2.1
  have hd : dist (E.S.aux_sym_195.aux_sym_344 x) (E.S.aux_sym_195.aux_sym_344 x') ≤ dist x.aux_sym_2728 x'.aux_sym_2728 := (E.S.aux_sym_195.dist_nnreal_eq_zero_lem x x').1
  have hl := E.S.aux_sym_195.dist_le_lem_147 y h0 h_step_51736
  have hy : 0 ≤ aux_sym_2804 y := dist_nonneg
  have : 2 * aux_sym_2804 y * dist (E.S.aux_sym_195.aux_sym_344 x) (E.S.aux_sym_195.aux_sym_344 x') ≤ 2 * aux_sym_2804 y * dist x.aux_sym_2728 x'.aux_sym_2728 :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  have := (abs_le.mp hl).2
  show E.S.aux_sym_195.b y (E.S.aux_sym_195.aux_sym_344 x) - _ ≤ E.S.aux_sym_195.b y (E.S.aux_sym_195.aux_sym_344 x')
  linarith

theorem aux_eq_lem_6330 (F : E.AuxNs1635) (j : Fin F.S.r) (ω : aux_sym_1797) :
    F.X.X' j ω = aux_sym_9732 F j ω + aux_sym_141.AuxNs5544.zmodDef_91 (F.S.N j) (F.X.U ω j) := by
  unfold aux_sym_9732
  exact (sub_add_cancel _ _).symm

theorem aux_lem_12231 (F : E.AuxNs1635) : AuxNs2909 (F.X.X 0) := by
  have h := F.X.aux_lem_18355 0 (Nat.zero_le _)
  have h1 := AuxNs2909.aux_decl_90 (AuxNs2909.snd h)
  exact (aux_iff_lem_1763.1 h1).1 ⟨0, by omega⟩

theorem aux_lem_20266 (F : E.AuxNs1635) : AuxNs2909 fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  AuxNs2909.aux_decl_90 (F.X.aux_lem_18355 F.S.r le_rfl)

theorem aux_lem_27952 (F : E.AuxNs1635) : AuxNs2909 fun ω (j : Fin F.S.r) => (aux_sym_9732 F j ω, F.X.U ω j) := by
  have h := F.X.aux_lem_18355 F.S.r le_rfl
  let e : ((i : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → aux_sym_8728 E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → aux_sym_8728 E.w.D F.S.aux_sym_3030) ≃
      ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N j) × aux_sym_8728 E.w.D F.S.aux_sym_3030) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → aux_sym_8728 E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - aux_sym_141.AuxNs5544.zmodDef_91 (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + aux_sym_141.AuxNs5544.zmodDef_91 (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : AuxNs2909 (aux_sym_352 (fun ω (j : Fin F.S.r) => (aux_sym_9732 F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    aux_sym_1069.aux_lem_17925 h e
  exact AuxNs2909.aux_decl_90 h2

theorem dist_le_lem_383 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs1635,
    dist (F.u ⊞₂ finsetDef_253 F) (aux_sym_5034 F ⊞₂ finsetDef_253 F) ^ 2 ≤
      (E.A : ℝ) ^ 2 * (8 * F.S.r * (10 * E.sc.T ^ 2) * (3 * (E.sc.e * E.sc.T ^ 2))) := by
  classical
  obtain ⟨c₁, h₁⟩ := dist_le_lem_171 (L := L)
  refine ⟨c₁ + 10, ?_⟩
  intro E hE F
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (by omega)
  obtain ⟨hcR, hZc, -⟩ := hE
  have hr := F.r_eq
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have h_step_49552 : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ aux_sym_1266 (by omega : c₁ + 10 ≠ 0)).trans hZc
  have h_step_53920 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (AuxNs2764.AuxNs1879.card_le_lem_24 E).trans hZT
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [AuxNs3964.A, Real.coe_toNNReal _ (mul_nonneg h_step_45916.le h_step_1054.le)]
  have h_step_37854 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hcR
  have aux_sym_514 : 2 ≤ E.aux_sym_2847 := le_trans (by omega) hcR
  have hm1 : 1 ≤ F.m' := F.fld_1701.trans F.aux_sym_2600
  have h_step_32598 : ∀ j, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.fld_2649, E.g, E.aux_sym_7415, E.fld_2971, AuxNs2764.AuxNs1879.aux_lem_20776 F j⟩
  have h_step_12497 : ∀ i : Fin F.S.r, aux_sym_7570 E.w E.sc F.m' (F.S.N i) := fun i => F.adm i (by have := i.isLt; omega)
  have h_step_41279 : ∀ i : Fin F.S.r, 0 ≤ F.σ i := by
    intro i
    have h1 := F.fld_670 (show (i : ℕ) ≤ F.r by have := i.isLt; omega)
    rw [F.fld_2615 F.r le_rfl] at h1
    exact h1
  have h_step_33826 : AuxNs2909 fun ω (j : Fin F.S.r) => (aux_sym_9732 F j ω, F.X.U ω j) := aux_lem_27952 F
  have h_step_54534 : ∀ i : Fin F.S.r, AuxNs2909 fun ω => (aux_sym_9732 F i ω, F.X.U ω i) := fun i =>
    (aux_iff_lem_1763.1 h_step_33826).1 i
  have h_step_7259 : ∀ i : Fin F.S.r, AuxNs2909 (aux_sym_9732 F i) := fun i => AuxNs2909.aux_decl_90 (h_step_54534 i)
  have h_step_27764 : ∀ i : Fin F.S.r, AuxNs2909 fun ω => F.X.U ω i := fun i => AuxNs2909.snd (h_step_54534 i)
  have hUX' : ∀ i : Fin F.S.r, AuxNs2909 (F.X.X' i) := fun i =>
    (aux_iff_lem_1763.1 (aux_lem_20266 F)).1 i
  have h_step_46140 : ∀ i : Fin F.S.r, auxDef_10189 (F.X.X' i) fun ω => (aux_sym_9732 F i ω, F.X.U ω i) := by
    intro i ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rw [aux_eq_lem_6330 F i ω, aux_eq_lem_6330 F i ω', h1, h2]
  set a : Fin F.S.r → E.w.W.M.F := fun i => E.ℛ.aux_sym_3555 (F.e i) (F.S.N i) (F.X.X' i) with ha
  set a' : Fin F.S.r → E.w.W.M.F := fun i => E.ℛ.aux_sym_3555 (F.e i) F.S.aux_sym_3030 (fun ω => F.X.U ω i) with ha'
  set s : Fin F.S.r → ℝ≥0 := fun i => (F.σ i / E.A).toNNReal with hs
  set b : Fin F.S.r → E.w.W.M.F := fun i => s i • aux_sym_9505 E.w.W (aux_sym_9732 F i) with hb
  set c : Fin F.S.r → E.w.W.M.F := fun i => a' i ⊞₂ b i with hc
  have haN : ∀ i, AuxNs3846 (a i) := fun i => E.ℛ.aux_sym_3123 (F.X.X' i) (h_step_32598 i) (h_step_12497 i) (hUX' i)
  have h_step_7382 : ∀ i, AuxNs3846 (a' i) := fun i => E.ℛ.aux_sym_3123 _ (h_step_32598 i) F.fld_755 (h_step_27764 i)
  have h_step_20824 : ∀ i, AuxNs3846 (b i) := fun i => (aux_lem_13361 (h_step_7259 i).1 : AuxNs3846 (aux_sym_9505 E.w.W (aux_sym_9732 F i))).smul _
  have h_step_7475 : ∀ i, AuxNs3846 (c i) := fun i => (E.w.toExt.aux_lem_1820).2.1 _ _ (h_step_7382 i) (h_step_20824 i)
  have haF : ∀ i, aux_sym_34 (fun ω => (aux_sym_9732 F i ω, F.X.U ω i)) (a i) := fun i =>
    aux_lem_28815 (h_step_46140 i) (E.ℛ.fix (F.X.X' i) (h_step_32598 i) (h_step_12497 i) (hUX' i))
  have h_step_4736 : ∀ i, aux_sym_34 (fun ω => (aux_sym_9732 F i ω, F.X.U ω i)) (a' i) := fun i =>
    aux_lem_28815 (fun ω ω' h => congrArg Prod.snd h) (E.ℛ.fix _ (h_step_32598 i) F.fld_755 (h_step_27764 i))
  have hbF : ∀ i, aux_sym_34 (fun ω => (aux_sym_9732 F i ω, F.X.U ω i)) (b i) := fun i =>
    (aux_lem_5172 _).1.smul _ _ (aux_lem_28815 (fun ω ω' h => congrArg Prod.fst h) (aux_sym_9660 (h_step_7259 i).1))
  have hcF : ∀ i, aux_sym_34 (fun ω => (aux_sym_9732 F i ω, F.X.U ω i)) (c i) := fun i =>
    (aux_lem_5172 _).1.box _ (h_step_4736 i) _ (hbF i)
  have h_step_23329 : (1 : ℝ) ≤ 2 * E.sc.T ^ 2 := by nlinarith
  have hrd : ∀ i (q : ℕ) [NeZero q] (X : aux_sym_1797 → aux_sym_8728 E.w.D q), aux_sym_7570 E.w E.sc F.m' q → AuxNs2909 X →
      aux_sym_2804 (E.ℛ.aux_sym_3555 (F.e i) q X) ≤ 2 * E.sc.T ^ 2 := by
    intro i q _ X hq hX
    have h := aux_sym_10207.AuxNs205.card_le_lem_167 E.ℛ hc1 aux_sym_514 (h_step_32598 i) hq hX
    refine aux_le_lem_9662 dist_nonneg (h.trans ?_) h_step_23329
    nlinarith
  have hna : ∀ i, aux_sym_2804 (a i) ≤ 10 * E.sc.T ^ 2 := fun i => (hrd i _ _ (h_step_12497 i) (hUX' i)).trans (by nlinarith)
  have h_step_46708 : ∀ i, aux_sym_2804 (a' i) ≤ 2 * E.sc.T ^ 2 := fun i => hrd i _ _ F.fld_755 (h_step_27764 i)
  have hnb : ∀ i, aux_sym_2804 (b i) ≤ E.sc.T := by
    intro i
    have hq := (h_step_12497 i).2
    have hF := AuxNs3964.log_card_eq_lem_20 E (aux_sym_9732 F i) (h_step_7259 i)
    have hcard : Real.log (Fintype.card (aux_sym_8728 E.w.D (F.S.N i))) =
        (Fintype.card E.w.D : ℝ) * Real.log (F.S.N i) := by
      have : (Fintype.card (aux_sym_8728 E.w.D (F.S.N i)) : ℝ) = ((F.S.N i : ℕ) : ℝ) ^ Fintype.card E.w.D := by
        simp [aux_sym_8728, Fintype.card_pi, ZMod.card]
      rw [this, Real.log_pow]
    have h_step_39879 : aux_sym_2804 (aux_sym_9505 E.w.W (aux_sym_9732 F i)) ≤ E.sc.T :=
      aux_le_lem_9662 dist_nonneg (by rw [hF, hcard]; exact hq) aux_sym_9572
    have hs1 : (s i : ℝ) ≤ 1 := by
      simp only [hs, Real.coe_toNNReal']
      refine max_le ?_ zero_le_one
      rw [div_le_one h_step_37854, hA]
      exact F.fld_1136 i
    show aux_sym_2804 (s i • aux_sym_9505 E.w.W (aux_sym_9732 F i)) ≤ E.sc.T
    rw [aux_sym_10020.aux_eq_lem_14871]
    calc (s i : ℝ) * aux_sym_2804 (aux_sym_9505 E.w.W (aux_sym_9732 F i)) ≤ 1 * E.sc.T :=
          mul_le_mul hs1 h_step_39879 dist_nonneg zero_le_one
      _ = E.sc.T := one_mul _
  have hnc : ∀ i, aux_sym_2804 (c i) ≤ 10 * E.sc.T ^ 2 := by
    intro i
    have h := aux_le_lem_3726 (E := E) (a' i) (b i)
    have := h_step_46708 i
    have := hnb i
    show aux_sym_2804 (a' i ⊞₂ b i) ≤ _
    nlinarith
  have h_step_53955 : ∀ i, aux_sym_2804 (b i) ≤ 10 * E.sc.T ^ 2 := fun i => (hnb i).trans (by nlinarith)
  have hd : ∀ i, dist (a i ⊞₂ b i) (c i) ≤ 3 * (E.sc.e * E.sc.T ^ 2) := fun i => h₁ E h_step_20940 F i
  have hd' : ∀ i, dist (a' i ⊞₂ b i) (c i) ≤ 0 := fun i => by simp [hc]
  have h1 := MeasureGaloisNs6.dist_finset_le_lem_8 E.w (fun i ω => (aux_sym_9732 F i ω, F.X.U ω i)) h_step_33826 a b c
    (10 * E.sc.T ^ 2) (3 * (E.sc.e * E.sc.T ^ 2)) haN h_step_20824 h_step_7475 haF hbF hcF hna h_step_53955 hnc hd
  have h2 := MeasureGaloisNs6.dist_finset_le_lem_8 E.w (fun i ω => (aux_sym_9732 F i ω, F.X.U ω i)) h_step_33826 a' b c
    (10 * E.sc.T ^ 2) 0 h_step_7382 h_step_20824 h_step_7475 h_step_4736 hbF hcF (fun i => (h_step_46708 i).trans (by nlinarith)) h_step_53955 hnc hd'
  rw [mul_zero] at h2
  have h_step_41701 : dist (aux_sym_4518 Finset.univ a' ⊞₂ aux_sym_4518 Finset.univ b) (aux_sym_4518 Finset.univ c) = 0 := by
    have := sq_nonneg (dist (aux_sym_4518 Finset.univ a' ⊞₂ aux_sym_4518 Finset.univ b) (aux_sym_4518 Finset.univ c))
    have h3 : dist (aux_sym_4518 Finset.univ a' ⊞₂ aux_sym_4518 Finset.univ b) (aux_sym_4518 Finset.univ c) ^ 2 = 0 := le_antisymm h2 this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h3
  rw [Fintype.card_fin] at h1
  have aux_sym_9897 : ∀ i : Fin F.S.r, (F.σ i).toNNReal = E.A * s i := by
    intro i
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (h_step_41279 i), Real.coe_toNNReal _ (div_nonneg (h_step_41279 i) h_step_37854.le)]
    field_simp
  have hτ : finsetDef_253 F = E.A • aux_sym_4518 Finset.univ b := by
    rw [aux_sym_9833.aux_sym_670]
    unfold finsetDef_253
    congr 1
    funext i
    rw [aux_sym_9897 i, ← smul_smul]
  have hu : F.u = E.A • aux_sym_4518 Finset.univ a := rfl
  have h_step_25903 : aux_sym_5034 F = E.A • aux_sym_4518 Finset.univ a' := rfl
  have hX : F.u ⊞₂ finsetDef_253 F = E.A • (aux_sym_4518 Finset.univ a ⊞₂ aux_sym_4518 Finset.univ b) := by
    rw [hu, hτ, aux_sym_7451]
  have hX' : aux_sym_5034 F ⊞₂ finsetDef_253 F = E.A • (aux_sym_4518 Finset.univ a' ⊞₂ aux_sym_4518 Finset.univ b) := by
    rw [h_step_25903, hτ, aux_sym_7451]
  rw [hX, hX', aux_sym_10020.aux_sym_9889]
  have h_step_35581 := dist_triangle (aux_sym_4518 Finset.univ a ⊞₂ aux_sym_4518 Finset.univ b) (aux_sym_4518 Finset.univ c)
    (aux_sym_4518 Finset.univ a' ⊞₂ aux_sym_4518 Finset.univ b)
  rw [dist_comm (aux_sym_4518 Finset.univ c), h_step_41701, add_zero] at h_step_35581
  have h0 := dist_nonneg (x := aux_sym_4518 Finset.univ a ⊞₂ aux_sym_4518 Finset.univ b) (y := aux_sym_4518 Finset.univ a' ⊞₂ aux_sym_4518 Finset.univ b)
  have hsq : dist (aux_sym_4518 Finset.univ a ⊞₂ aux_sym_4518 Finset.univ b) (aux_sym_4518 Finset.univ a' ⊞₂ aux_sym_4518 Finset.univ b) ^ 2 ≤
      dist (aux_sym_4518 Finset.univ a ⊞₂ aux_sym_4518 Finset.univ b) (aux_sym_4518 Finset.univ c) ^ 2 :=
    pow_le_pow_left₀ h0 h_step_35581 2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (hsq.trans h1) (sq_nonneg _)

end AuxNs3961

open AuxNs3961 in
theorem aux_lem_25917 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      E.S.b F.B (E.S.aux_sym_344 (F.u ⊞₂ AuxNs2213.finsetDef_253 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.aux_sym_344 (AuxNs2213.aux_sym_5034 F ⊞₂ AuxNs2213.finsetDef_253 F)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := AuxNs3961.dist_le_lem_383 (L := L)
  obtain ⟨c₂, h₂⟩ := AuxNs3964.aux_le_lem_8427 (L := L)
  refine ⟨0, c₁ + c₂ + 2 * k + 10, ?_⟩
  intro E hE F _
  have hd := h₁ E (hE.mono (by omega)) F
  have hB := h₂ E (hE.mono (by omega)) F.m (F.S.N 0) (E.aux_sym_8338 F.v) (F.X.X 0) F.aux_sym_10919 (aux_lem_12231 F)
  obtain ⟨hcR, hZc, -⟩ := hE
  set x := F.u ⊞₂ AuxNs2213.finsetDef_253 F with hx
  set x' := AuxNs2213.aux_sym_5034 F ⊞₂ AuxNs2213.finsetDef_253 F with hx'
  have hb := dist_le_lem_138 E F.B x x'
  have h_step_46732 : dist x.aux_sym_2728 x'.aux_sym_2728 ≤ dist x x' := aux_sym_4249.aux_sym_6440.dist_le_lem_184 (aux_sym_9833.Field.MeasureGaloisNs125.aux_eq_lem_10165 E.w.toAuxStruct6) x x'
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have h_step_49552 : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < E.sc.T := by linarith
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [AuxNs3964.A, Real.coe_toNNReal _ (mul_nonneg h_step_45916.le h_step_1054.le)]
  have h_step_45489 : E.Z ^ (2 * k + 4) ≤ E.sc.T := (pow_le_pow_right₀ aux_sym_1266 (by omega)).trans hZc
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ aux_sym_1266 (by omega)).trans h_step_45489
  have hr : (F.S.r : ℝ) ≤ E.sc.T := by
    rw [F.r_eq]; exact ((Nat.cast_le.2 F.r_le).trans F.fld_2145).trans hZT
  have he0 : 0 < E.sc.e := E.sc.aux_sym_1729
  have he : E.sc.e * E.sc.T ^ 8 ≤ 1 := by
    have h1 : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
    have h2 : E.sc.T ^ 8 ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 (by omega)
    calc E.sc.e * E.sc.T ^ 8 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ E.aux_sym_2847 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have aux_sym_1930 : 0 ≤ aux_sym_2804 F.B := dist_nonneg
  have hnB : aux_sym_2804 F.B ≤ E.Z := (pow_le_pow_iff_left₀ aux_sym_1930 h_step_1054.le two_ne_zero).1 hB
  set D := dist x x' with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have aux_sym_8433 : D ^ 2 ≤ (E.g.β * E.Z) ^ 2 * (240 * F.S.r * E.sc.e * E.sc.T ^ 4) := by
    calc D ^ 2 ≤ _ := hd
      _ = _ := by rw [hA]; ring
  have h2 : 2 * aux_sym_2804 F.B * dist x.aux_sym_2728 x'.aux_sym_2728 ≤ 2 * E.Z * D := by
    have := mul_le_mul hnB h_step_46732 dist_nonneg h_step_1054.le
    nlinarith
  have hM : 960 * E.Z ^ (2 * k + 4) * F.S.r * E.sc.e * E.sc.T ^ 4 ≤ 1 := by
    have h_step_11853 : (960 : ℝ) ≤ E.sc.T ^ 2 := by nlinarith
    calc 960 * E.Z ^ (2 * k + 4) * F.S.r * E.sc.e * E.sc.T ^ 4 ≤
          E.sc.T ^ 2 * E.sc.T * E.sc.T * E.sc.e * E.sc.T ^ 4 := by gcongr
      _ = E.sc.e * E.sc.T ^ 8 := by ring
      _ ≤ 1 := he
  have h3 : 2 * E.Z * D ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    set w := (E.Z ^ k)⁻¹ with hw
    have hw0 : 0 < w := by positivity
    have h_step_22276 : (E.Z ^ k) ^ 2 * w ^ 2 = 1 := by
      rw [← mul_pow, hw, mul_inv_cancel₀ (by positivity), one_pow]
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
    calc (2 * E.Z * D) ^ 2 = 4 * E.Z ^ 2 * D ^ 2 := by ring
      _ ≤ 4 * E.Z ^ 2 * ((E.g.β * E.Z) ^ 2 * (240 * F.S.r * E.sc.e * E.sc.T ^ 4)) := by gcongr
      _ = E.g.β ^ 2 * (960 * ((E.Z ^ k) ^ 2 * E.Z ^ 4) * F.S.r * E.sc.e * E.sc.T ^ 4) * w ^ 2 := by
        linear_combination (-(960 * E.g.β ^ 2 * E.Z ^ 4 * F.S.r * E.sc.e * E.sc.T ^ 4)) * h_step_22276
      _ ≤ E.g.β ^ 2 * 1 * w ^ 2 := by
        gcongr
        rw [show (E.Z ^ k) ^ 2 * E.Z ^ 4 = E.Z ^ (2 * k + 4) by ring]
        exact hM
      _ = (E.g.β * w) ^ 2 := by ring
  linarith

end aux_sym_10207.AuxNs3964.AuxNs2213

end
