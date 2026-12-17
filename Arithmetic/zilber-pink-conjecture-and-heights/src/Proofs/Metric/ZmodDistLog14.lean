module
public import Proofs.Metric.DistLogNnreal11
public import Proofs.ZMod.Zmod5
public import Proofs.Metric.DistSqrtNnrealLe2
public import Proofs.Metric.ZmodDistLog12
public import Proofs.Metric.DistNnrealFinsetEq13
public import Proofs.Metric.DistNnrealFinsetEq15
public import Proofs.Metric.DistNnrealFinsetEq7
public import Proofs.ZMod.ZmodFinsetCard35
public import Proofs.Measure.MeasureMatrixRingHom5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs1182
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833

def zmodDef_172 {σ : Type} {P n : ℕ} (aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod P) (α : σ) : aux_sym_1797 → Fin n → ZMod P :=
  fun ω k => aux_sym_7418 ω k α

def zmodNnrealDef_30 (w : AuxNs1686) {σ : Type} {q : σ → ℕ} (Ω v : σ → ℕ) {P n : ℕ} (S : ∀ α, (aux_sym_1797 → ZMod (q α)) → w.A.M.F)
    (X : ∀ α, aux_sym_1797 → ZMod (q α)) (aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod P) (α : σ) : w.A.M.F :=
  (S α (X α) ⊞₂ (n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) ⊞₂
    aux_sym_9505 w.A.toAuxStruct53 (zmodDef_172 aux_sym_7418 α)


theorem of_nnreal_lem_368 {Y : Type} [MulAction (↥auxDef_4947) Y] [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y]
    [IsIsometricSMul (↥auxDef_4947) Y] [SMulCommClass (↥auxDef_4947) ℝ≥0 Y] {Γ : Type} {Z : aux_sym_1797 → Γ} {x y : Y}
    (hx : aux_sym_1256.aux_sym_34 Z x) (hy : aux_sym_1256.aux_sym_34 Z y) : aux_sym_1256.aux_sym_34 Z (x ⊞₂ y) := by
  intro g hg
  rw [aux_sym_5795, hx g hg, hy g hg]

theorem of_nnreal_lem_389 {Y : Type} [MulAction (↥auxDef_4947) Y] [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y]
    [IsIsometricSMul (↥auxDef_4947) Y] [SMulCommClass (↥auxDef_4947) ℝ≥0 Y] {Γ : Type} {Z : aux_sym_1797 → Γ} {x : Y} (c : ℝ≥0)
    (hx : aux_sym_1256.aux_sym_34 Z x) : aux_sym_1256.aux_sym_34 Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem aux_lem_10736 {Γ Δ : Type} (Z : aux_sym_1797 → Γ) (f : Γ → Δ) : auxDef_10189 (f ∘ Z) Z := by
  intro ω ω' h
  simp only [Function.comp_apply, h]

theorem aux_lem_26815 {Γ Δ : Type} (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z (aux_sym_352 Z Z') := by
  intro ω ω' h
  exact (Prod.ext_iff.mp h).1

theorem aux_lem_27856 {Γ Δ : Type} (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z' (aux_sym_352 Z Z') := by
  intro ω ω' h
  exact (Prod.ext_iff.mp h).2

theorem aux_lem_11117 {σ : Type} {Γ : σ → Type} (Z : ∀ α, aux_sym_1797 → Γ α) (α : σ) :
    auxDef_10189 (Z α) (fun ω β => Z β ω) := by
  intro ω ω' h
  exact congrFun h α

theorem eq_of_nnreal_finset_lem_13 {Y : Type} [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y] {κ : Type} (c : ℝ≥0) (s : Finset κ)
    (u : κ → Y) : c • aux_sym_4518 s u = aux_sym_4518 s fun i => c • u i := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, aux_sym_7451, ih]

theorem of_zmod_lem_152 {σ : Type} [Fintype σ] [DecidableEq σ] {P n : ℕ} [NeZero P] {aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod P}
    (hW : AuxNs2909 aux_sym_7418) : AuxNs2909 fun ω α => zmodDef_172 aux_sym_7418 α ω := by
  have := hW.comp (aux_lem_18682 (Equiv.piComm fun (_ : Fin n) (_ : σ) => ZMod P))
  exact this

theorem aux_eq_zero_lem_590 {K : Type} [Field K] (W : AuxStruct53 K) {Γ : Type} {Z : aux_sym_1797 → Γ} (h : Loc Z) :
    (aux_sym_9505 W Z).aux_sym_181 = 0 := (W.aux_eq_zero_lem_665 (aux_lem_15041 h)).1

variable (w : AuxNs1686) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

theorem aux_sym_2044 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (aux_sym_1797 → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, AuxNs2909 X → (S α X).aux_sym_181 = 0) {X : ∀ α, aux_sym_1797 → ZMod (q α)} {P n : ℕ} [NeZero P]
    {aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod P} (h_step_16836 : AuxNs2909 (aux_sym_352 (fun ω α => X α ω) aux_sym_7418)) :
    (aux_sym_4518 Finset.univ (fun α => S α (X α)) ⊞₂
        (n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 aux_sym_7418 =
      aux_sym_4518 Finset.univ (zmodNnrealDef_30 w Ω v S X aux_sym_7418) := by
  classical
  obtain ⟨h_step_10031, h_step_25290, hI⟩ := aux_sym_3104.mp h_step_16836
  obtain ⟨h_step_6166, hXI⟩ := aux_iff_lem_1763.mp h_step_10031
  have hB := of_zmod_lem_73 h_step_16836
  have h_step_50614 : ∀ α, Loc (X α) := hXI.1
  have h_step_6581 : ∀ α, auxDef_10189 (zmodDef_211 (Ω α) (v α) (X α)) (X α) := fun α =>
    aux_lem_10736 (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_step_47016 : ∀ α, Loc (zmodDef_211 (Ω α) (v α) (X α)) := fun α =>
    (h_step_50614 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_step_51990 : AuxNs2970 fun α => zmodDef_211 (Ω α) (v α) (X α) :=
    aux_lem_30452 hXI fun α x => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨h_step_47483, h_step_39144⟩ := aux_iff_lem_1763.mp (of_zmod_lem_152 h_step_25290)
  have h_step_41594 : aux_sym_9505 w.A.toAuxStruct53 (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω) =
      aux_sym_4518 Finset.univ fun α => aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α)) := by
    rw [← aux_eq_lem_4154 w.A.toAuxStruct53 h_step_51990 h_step_47016]
    simp only [aux_sym_4646, Pi.one_apply, one_smul]
  have h_step_5656 : aux_sym_9505 w.A.toAuxStruct53 aux_sym_7418 = aux_sym_4518 Finset.univ fun α => aux_sym_9505 w.A.toAuxStruct53 (zmodDef_172 aux_sym_7418 α) := by
    have h := aux_eq_lem_4154 w.A.toAuxStruct53 h_step_39144 h_step_39144.1
    simp only [aux_sym_4646, Pi.one_apply, one_smul] at h
    rw [h]
    refine aux_eq_lem_12077 ?_ ?_
    · intro ω ω' h
      funext k α
      exact congrFun (congrFun h α) k
    · intro ω ω' h
      funext α k
      exact congrFun (congrFun h k) α
  rw [h_step_41594, h_step_5656, eq_of_nnreal_finset_lem_13]
  have h_step_43600 : ∀ α, aux_sym_1256.aux_sym_34 (X α) (S α (X α)) := fun α => (hS α).aux_sym_35 (h_step_6166 α)
  have h_step_37408 : ∀ α, aux_sym_1256.aux_sym_34 (X α) ((n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) :=
    fun α => of_nnreal_lem_389 _ ((aux_sym_9660 (h_step_47016 α)).mono (h_step_6581 α))
  have h1 := (dist_finset_eq_lem_2 w.A hXI (x := fun α => S α (X α))
    (x' := fun α => (n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α)))
    (fun α => ⟨h_step_43600 α, hS0 α _ (h_step_6166 α)⟩)
    (fun α => ⟨h_step_37408 α, by rw [aux_sym_6440.aux_sym_1080, aux_eq_zero_lem_590 _ (h_step_47016 α), mul_zero]⟩)).2.2
  rw [h1]
  have h2 := (dist_finset_eq_lem_2 w.A hB
    (x := fun α => S α (X α) ⊞₂ (n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α)))
    (x' := fun α => aux_sym_9505 w.A.toAuxStruct53 (zmodDef_172 aux_sym_7418 α))
    (fun α => ⟨(of_nnreal_lem_368 (h_step_43600 α) (h_step_37408 α)).mono (aux_lem_26815 _ _), by
      rw [aux_sym_6440.aux_eq_lem_2289, hS0 α _ (h_step_6166 α), aux_sym_6440.aux_sym_1080, aux_eq_zero_lem_590 _ (h_step_47016 α)]; simp⟩)
    (fun α => ⟨(aux_sym_9660 (h_step_39144.1 α)).mono (aux_lem_27856 _ _), aux_eq_zero_lem_590 _ (h_step_39144.1 α)⟩)).2.2
  rw [h2]
  rfl

theorem log_finset_eq_of_zmod_lem (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (aux_sym_1797 → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, AuxNs2909 X → (S α X).aux_sym_181 = 0) {X : ∀ α, aux_sym_1797 → ZMod (q α)} {P n : ℕ} [NeZero P]
    {aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod P} (h_step_16836 : AuxNs2909 (aux_sym_352 (fun ω α => X α ω) aux_sym_7418)) :
    aux_sym_2804 (aux_sym_4518 Finset.univ (zmodNnrealDef_30 w Ω v S X aux_sym_7418)) ^ 2 = ∑ α, (aux_sym_2804 (S α (X α)) ^ 2 + (n : ℝ) ^ 2 * Real.log (v α) +
      2 * n * aux_sym_6129 (S α (X α)) (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) + n * Real.log P) := by
  classical
  obtain ⟨h_step_10031, h_step_25290, hI⟩ := aux_sym_3104.mp h_step_16836
  obtain ⟨h_step_6166, hXI⟩ := aux_iff_lem_1763.mp h_step_10031
  have hB := of_zmod_lem_73 h_step_16836
  have h_step_50614 : ∀ α, Loc (X α) := hXI.1
  have h_step_6581 : ∀ α, auxDef_10189 (zmodDef_211 (Ω α) (v α) (X α)) (X α) := fun α =>
    aux_lem_10736 (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_step_47016 : ∀ α, Loc (zmodDef_211 (Ω α) (v α) (X α)) := fun α =>
    (h_step_50614 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨h_step_47483, h_step_39144⟩ := aux_iff_lem_1763.mp (of_zmod_lem_152 h_step_25290)
  have h_step_44254 : ∀ α, auxDef_10189 (zmodDef_172 aux_sym_7418 α) aux_sym_7418 := fun α ω ω' h => by
    funext k
    simp only [zmodDef_172, h]
  have h_step_55388 : ∀ α, Indep (X α) (zmodDef_172 aux_sym_7418 α) := fun α => hI.mono (aux_lem_11117 X α) (h_step_44254 α)
  have h_step_43600 : ∀ α, aux_sym_1256.aux_sym_34 (X α) (S α (X α)) := fun α => (hS α).aux_sym_35 (h_step_6166 α)
  have h_step_37408 : ∀ α, aux_sym_1256.aux_sym_34 (X α) ((n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) :=
    fun α => of_nnreal_lem_389 _ ((aux_sym_9660 (h_step_47016 α)).mono (h_step_6581 α))
  have h_step_26231 : ∀ α, aux_sym_1256.aux_sym_34 (aux_sym_352 (X α) (zmodDef_172 aux_sym_7418 α)) (zmodNnrealDef_30 w Ω v S X aux_sym_7418 α) ∧
      (zmodNnrealDef_30 w Ω v S X aux_sym_7418 α).aux_sym_181 = 0 := fun α =>
    ⟨of_nnreal_lem_368 ((of_nnreal_lem_368 (h_step_43600 α) (h_step_37408 α)).mono (aux_lem_26815 _ _))
      ((aux_sym_9660 (h_step_39144.1 α)).mono (aux_lem_27856 _ _)), by
      unfold zmodNnrealDef_30
      rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_eq_lem_2289, hS0 α _ (h_step_6166 α), aux_sym_6440.aux_sym_1080, aux_eq_zero_lem_590 _ (h_step_47016 α),
        aux_eq_zero_lem_590 _ (h_step_39144.1 α)]
      simp⟩
  have h := (dist_finset_eq_lem_2 w.A hB h_step_26231 h_step_26231).2.1
  rw [← aux_sym_2604, h]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [aux_sym_2604]
  unfold zmodNnrealDef_30
  have h0 := (aux_eq_zero_lem_205 (W := w.A.toAuxStruct53) (h_step_55388 α) (of_nnreal_lem_368 (h_step_43600 α) (h_step_37408 α))).2
  have e1 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) ^ 2 = Real.log (v α) := by
    rw [aux_eq_lem_12804 (h_step_47016 α), AuxNs2909.H (of_zmod_lem_274 (hq α) (h_step_6166 α)), ZMod.card]
  have e2 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_172 aux_sym_7418 α)) ^ 2 = n * Real.log P := by
    rw [aux_eq_lem_12804 (h_step_39144.1 α), AuxNs2909.H (h_step_47483 α), Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
      Real.log_pow]
  rw [aux_eq_lem_15214, aux_eq_lem_15214, h0, aux_eq_lem_14871, eq_of_nnreal_lem_359]
  simp only [NNReal.coe_natCast]
  rw [mul_pow, e1, e2]
  ring

theorem dist_finset_le_of_zmod_lem_3 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (aux_sym_1797 → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, AuxNs2909 X → (S α X).aux_sym_181 = 0) {X : ∀ α, aux_sym_1797 → ZMod (q α)} (P : Nat.Primes)
    {n : ℕ} {aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod (P : ℕ)} (h_step_16836 : AuxNs2909 (aux_sym_352 (fun ω α => X α ω) aux_sym_7418)) {T τ σ₀ : ℝ}
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ) (h_step_38468 : τ ≤ 1 / 4)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : aux_sym_1797 → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ n * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (aux_sym_76 (X α) (κ ∘ Z)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) (S α (X α) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) ≤ σ₀)
    (k : Fin n) (g : ↥auxDef_4947) (hg : (∀ α, aux_decl_574 g (X α) = aux_sym_76 (X α) fun ω => ((aux_sym_7418 ω k α).val : ℤ)) ∧ aux_decl_574 g aux_sym_7418 = aux_sym_7418) :
    dist (g • aux_sym_4518 Finset.univ (zmodNnrealDef_30 w Ω v S X aux_sym_7418)) (aux_sym_4518 Finset.univ (zmodNnrealDef_30 w Ω v S X aux_sym_7418)) ≤
      √(Fintype.card σ : ℝ) * (σ₀ + n * (2 * aux_sym_2300 (2 * τ) T)) := by
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  classical
  obtain ⟨h_step_10031, h_step_25290, hI⟩ := aux_sym_3104.mp h_step_16836
  obtain ⟨h_step_6166, hXI⟩ := aux_iff_lem_1763.mp h_step_10031
  have hB := of_zmod_lem_73 h_step_16836
  have h_step_50614 : ∀ α, Loc (X α) := hXI.1
  have h_step_6581 : ∀ α, auxDef_10189 (zmodDef_211 (Ω α) (v α) (X α)) (X α) := fun α =>
    aux_lem_10736 (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_step_47016 : ∀ α, Loc (zmodDef_211 (Ω α) (v α) (X α)) := fun α =>
    (h_step_50614 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨h_step_47483, h_step_39144⟩ := aux_iff_lem_1763.mp (of_zmod_lem_152 h_step_25290)
  have h_step_44254 : ∀ α, auxDef_10189 (zmodDef_172 aux_sym_7418 α) aux_sym_7418 := fun α ω ω' h => by
    funext k
    simp only [zmodDef_172, h]
  have h_step_55388 : ∀ α, Indep (X α) (zmodDef_172 aux_sym_7418 α) := fun α => hI.mono (aux_lem_11117 X α) (h_step_44254 α)
  have h_step_43600 : ∀ α, aux_sym_1256.aux_sym_34 (X α) (S α (X α)) := fun α => (hS α).aux_sym_35 (h_step_6166 α)
  have h_step_37408 : ∀ α, aux_sym_1256.aux_sym_34 (X α) ((n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) :=
    fun α => of_nnreal_lem_389 _ ((aux_sym_9660 (h_step_47016 α)).mono (h_step_6581 α))
  have h_step_26231 : ∀ α, aux_sym_1256.aux_sym_34 (aux_sym_352 (X α) (zmodDef_172 aux_sym_7418 α)) (zmodNnrealDef_30 w Ω v S X aux_sym_7418 α) ∧
      (zmodNnrealDef_30 w Ω v S X aux_sym_7418 α).aux_sym_181 = 0 := fun α =>
    ⟨of_nnreal_lem_368 ((of_nnreal_lem_368 (h_step_43600 α) (h_step_37408 α)).mono (aux_lem_26815 _ _))
      ((aux_sym_9660 (h_step_39144.1 α)).mono (aux_lem_27856 _ _)), by
      unfold zmodNnrealDef_30
      rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_eq_lem_2289, hS0 α _ (h_step_6166 α), aux_sym_6440.aux_sym_1080, aux_eq_zero_lem_590 _ (h_step_47016 α),
        aux_eq_zero_lem_590 _ (h_step_39144.1 α)]
      simp⟩
  set aux_sym_9454 : σ → aux_sym_1797 → ℤ := fun α ω => ((aux_sym_7418 ω k α).val : ℤ) with h_step_7449
  set c : ℝ := σ₀ + n * (2 * aux_sym_2300 (2 * τ) T) with hc
  have h_step_11129 : ∀ α, aux_decl_574 g (zmodDef_172 aux_sym_7418 α) = zmodDef_172 aux_sym_7418 α := fun α => by
    funext ω k
    have h := congrFun hg.2 ω
    simp only [aux_decl_574, zmodDef_172, Function.comp_apply] at h ⊢
    exact congrFun (congrFun h k) α
  have h_step_39728 : ∀ α, Indep (X α) (aux_sym_9454 α) := fun α =>
    (h_step_55388 α).mono (fun _ _ h => h) (aux_lem_10736 (zmodDef_172 aux_sym_7418 α) fun c => ((c k).val : ℤ))
  have h_step_19512 : ∀ α, AuxNs2909 (aux_sym_76 (X α) (aux_sym_9454 α)) := fun α =>
    (Indep.aux_sym_4519 (h_step_6166 α) (h_step_55388 α) fun c => Equiv.addRight ((((c k).val : ℤ)) : ZMod (q α))).1
  have h_step_30780 : ∀ α, auxDef_10189 (aux_sym_76 (X α) (aux_sym_9454 α)) (aux_sym_352 (X α) (zmodDef_172 aux_sym_7418 α)) := fun α ω ω' h => by
    have h1 := (Prod.ext_iff.mp h).1
    have h2 := (Prod.ext_iff.mp h).2
    simp only [aux_sym_76, aux_sym_9454] at h1 h2 ⊢
    rw [h1, show aux_sym_7418 ω k α = aux_sym_7418 ω' k α from congrFun h2 k]
  have h_step_7186 : ∀ α, auxDef_10189 (zmodDef_211 (Ω α) (v α) (aux_sym_76 (X α) (aux_sym_9454 α))) (aux_sym_76 (X α) (aux_sym_9454 α)) := fun α =>
    aux_lem_10736 _ fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_step_34303 : ∀ α, Loc (aux_sym_76 (X α) (aux_sym_9454 α)) := fun α => (hB.1 α).comp fun p : ZMod (q α) × (Fin n → ZMod P) =>
    p.1 + (((p.2 k).val : ℤ) : ZMod (q α))
  have h_step_19408 : ∀ α, Loc (zmodDef_211 (Ω α) (v α) (aux_sym_76 (X α) (aux_sym_9454 α))) := fun α =>
    (h_step_34303 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have hswap : ∀ α, zmodNnrealDef_30 w Ω v S X aux_sym_7418 α = (S α (X α) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (zmodDef_172 aux_sym_7418 α)) ⊞₂
      (n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α)) := fun α => by
    unfold zmodNnrealDef_30
    have h := (dist_eq_lem_62 (W := w.A.toAuxStruct53) (h_step_55388 α).symm (aux_lem_13361 (h_step_39144.1 α)) (aux_sym_9660 (h_step_39144.1 α))
      (h_step_43600 α) (h_step_37408 α)).2
    rw [aux_sym_7494, h, aux_sym_7494 (aux_sym_9505 _ _)]
  have h_step_5461 : ∀ α, g • zmodNnrealDef_30 w Ω v S X aux_sym_7418 α = (S α (aux_sym_76 (X α) (aux_sym_9454 α)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (zmodDef_172 aux_sym_7418 α)) ⊞₂
      (n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (aux_sym_76 (X α) (aux_sym_9454 α))) := fun α => by
    have h_step_35170 : aux_decl_574 g (zmodDef_211 (Ω α) (v α) (X α)) = zmodDef_211 (Ω α) (v α) (aux_decl_574 g (X α)) := rfl
    rw [hswap, aux_sym_5795, aux_sym_5795, smul_comm, aux_sym_7913 g (h_step_39144.1 α), aux_sym_7913 g (h_step_47016 α), h_step_11129, hS α g (X α) (h_step_6166 α), h_step_35170,
      hg.1 α]
  have h_step_40399 : ∀ α, aux_sym_1256.aux_sym_34 (aux_sym_352 (X α) (zmodDef_172 aux_sym_7418 α)) (g • zmodNnrealDef_30 w Ω v S X aux_sym_7418 α) ∧
      (g • zmodNnrealDef_30 w Ω v S X aux_sym_7418 α).aux_sym_181 = 0 := fun α => by
    rw [h_step_5461]
    refine ⟨of_nnreal_lem_368 (of_nnreal_lem_368 (((hS α).aux_sym_35 (h_step_19512 α)).mono (h_step_30780 α))
      ((aux_sym_9660 (h_step_39144.1 α)).mono (aux_lem_27856 _ _))) (of_nnreal_lem_389 _ (((aux_sym_9660 (h_step_19408 α)).mono (h_step_7186 α)).mono
      (h_step_30780 α))), ?_⟩
    rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_eq_lem_2289, hS0 α _ (h_step_19512 α), aux_sym_6440.aux_sym_1080, aux_eq_zero_lem_590 _ (h_step_19408 α),
      aux_eq_zero_lem_590 _ (h_step_39144.1 α)]
    simp
  have aux_sym_3753 : ∀ α, dist (g • zmodNnrealDef_30 w Ω v S X aux_sym_7418 α) (zmodNnrealDef_30 w Ω v S X aux_sym_7418 α) ≤ c := fun α => by
    rw [h_step_5461, hswap]
    have h1 : dist (S α (aux_sym_76 (X α) (aux_sym_9454 α)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (zmodDef_172 aux_sym_7418 α))
        (S α (X α) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (zmodDef_172 aux_sym_7418 α)) ≤ σ₀ :=
      hshift α (Fin n → ZMod P) (zmodDef_172 aux_sym_7418 α) (fun c => ((c k).val : ℤ)) (h_step_55388 α) (h_step_39144.1 α)
        (le_of_eq (by rw [AuxNs2909.H (h_step_47483 α), Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
          Real.log_pow]))
        (fun c => ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt (c k)⟩)
    have hpr : aux_sym_297 (fun ω => zmodDef_211 (Ω α) (v α) (aux_sym_76 (X α) (aux_sym_9454 α)) ω ≠ zmodDef_211 (Ω α) (v α) (X α) ω) ≤ τ :=
      le_trans (zmod_le_lem_14 (hq α) (h_step_6166 α) (h_step_39728 α) (B := ((P : ℕ) : ℝ))
        (fun ω => ⟨Int.natCast_nonneg _, by simp only [aux_sym_9454, Int.cast_natCast]; exact_mod_cast ZMod.val_lt _⟩))
        (hτ α)
    have hP1 : 1 ≤ (P : ℕ) := P.2.one_lt.le
    have h_step_54887 : 1 ≤ Ω α := Nat.pos_of_ne_zero fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
    have h_step_508 : (v α : ℝ) ≤ (P : ℕ) * q α := by
      have : v α ≤ q α := by rw [hq α]; exact Nat.le_mul_of_pos_left _ h_step_54887
      exact_mod_cast le_trans this (Nat.le_mul_of_pos_left _ hP1)
    have aux_sym_10642 : (0 : ℝ) < v α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    have h_step_31128 : 0 ≤ τ := le_trans (by positivity) (hτ α)
    have aux_sym_4786 : 0 ≤ T := le_trans (Real.log_nonneg (by
      have : (1 : ℝ) ≤ v α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))
      linarith)) (hT α)
    have h_step_9234 : Real.log (Fintype.card (ZMod (v α))) ≤ T := by
      rw [ZMod.card]
      exact le_trans (Real.log_le_log aux_sym_10642 h_step_508) (hT α)
    have h2 : dist (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (aux_sym_76 (X α) (aux_sym_9454 α))))
        (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) ≤ 2 * aux_sym_2300 τ T :=
      dist_le_of_log_card_lem_3 w.A.toAuxStruct53 (h_step_19408 α) (h_step_47016 α) hpr (by linarith) h_step_9234
    have hmono : aux_sym_2300 τ T ≤ aux_sym_2300 (2 * τ) T := by
      unfold aux_sym_2300
      apply Real.sqrt_le_sqrt
      have := Real.binEntropy_strictMonoOn.monotoneOn ⟨h_step_31128, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith : τ ≤ 2 * τ)
      nlinarith
    calc _ ≤ dist (S α (aux_sym_76 (X α) (aux_sym_9454 α)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (zmodDef_172 aux_sym_7418 α))
          (S α (X α) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (zmodDef_172 aux_sym_7418 α)) +
          dist ((n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (aux_sym_76 (X α) (aux_sym_9454 α))))
            ((n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) := dist_lem_19 _ _ _ _
      _ ≤ c := by
        rw [aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_natCast]
        have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have := mul_le_mul_of_nonneg_left (le_trans h2 (by linarith : 2 * aux_sym_2300 τ T ≤ 2 * aux_sym_2300 (2 * τ) T)) aux_sym_1930
        linarith
  have hd := (dist_finset_eq_lem_2 w.A hB h_step_40399 h_step_26231).1
  rw [eq_of_finset_lem_52]
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · have : dist (aux_sym_4518 Finset.univ fun α => g • zmodNnrealDef_30 w Ω v S X aux_sym_7418 α) (aux_sym_4518 Finset.univ (zmodNnrealDef_30 w Ω v S X aux_sym_7418)) ^ 2
        = 0 := by rw [hd]; simp
    have h0 : dist (aux_sym_4518 Finset.univ fun α => g • zmodNnrealDef_30 w Ω v S X aux_sym_7418 α) (aux_sym_4518 Finset.univ (zmodNnrealDef_30 w Ω v S X aux_sym_7418))
        = 0 := (pow_eq_zero_iff two_ne_zero).mp this
    rw [h0, Fintype.card_eq_zero]
    simp
  · have hc0 : 0 ≤ c := le_trans dist_nonneg (aux_sym_3753 α₀)
    have hsq : dist (aux_sym_4518 Finset.univ fun α => g • zmodNnrealDef_30 w Ω v S X aux_sym_7418 α) (aux_sym_4518 Finset.univ (zmodNnrealDef_30 w Ω v S X aux_sym_7418)) ^ 2
        ≤ (Fintype.card σ : ℝ) * c ^ 2 := by
      rw [hd]
      calc ∑ α, dist (g • zmodNnrealDef_30 w Ω v S X aux_sym_7418 α) (zmodNnrealDef_30 w Ω v S X aux_sym_7418 α) ^ 2 ≤ ∑ _α : σ, c ^ 2 :=
            Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (aux_sym_3753 α) 2
        _ = (Fintype.card σ : ℝ) * c ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Real.sqrt_sq hc0, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq

end aux_sym_9833.AuxNs1182
