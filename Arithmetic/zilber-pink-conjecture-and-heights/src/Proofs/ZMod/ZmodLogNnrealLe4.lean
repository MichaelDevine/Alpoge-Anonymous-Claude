module
public import Proofs.Metric.DistLogNnreal11
public import Proofs.ZMod.Zmod5
public import Proofs.Metric.DistSqrtNnrealLe2
public import Proofs.Metric.ZmodDistLog12
public import Proofs.Metric.DistNnrealFinsetEq13
public import Proofs.Metric.DistNnrealFinsetEq15
public import Proofs.Metric.DistNnrealFinsetEq7
public import Proofs.Measure.MeasureMatrixRingHom5
public import Proofs.Metric.ZmodDistLog14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs1182
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833

theorem aux_le_lem_10045 (w : AuxNs1686) (P : Nat.Primes) (a b : w.A.M.F) :
    aux_sym_6129 a b ≤ aux_sym_6129 (w.A.auxDef_6224 P a) (w.A.auxDef_6224 P b) := by
  have h1 := dist_lem a b
  have h2 := dist_lem (w.A.auxDef_6224 P a) (w.A.auxDef_6224 P b)
  rw [aux_sym_279.aux_eq_lem_7953, aux_sym_279.aux_eq_lem_7953] at h2
  have h3 := w.dist_le_lem_162 P a b
  have h4 := dist_nonneg (x := w.A.auxDef_6224 P a) (y := w.A.auxDef_6224 P b)
  nlinarith

theorem aux_eq_lem_11707 (w : AuxNs1686) (P : Nat.Primes) {Γ : Type} {Z : aux_sym_1797 → Γ} (h : Loc Z) :
    w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 Z) = aux_sym_9505 (w.A.res P) Z :=
  w.A.aux_eq_lem_9831 P (aux_lem_15041 h)

theorem of_nnreal_lem_22 {Y : Type} [MulAction (↥auxDef_4947) Y] [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y]
    [IsIsometricSMul (↥auxDef_4947) Y] [SMulCommClass (↥auxDef_4947) ℝ≥0 Y] {Γ : Type} {Z : aux_sym_1797 → Γ} {x y : Y}
    (hx : aux_sym_1256.aux_sym_34 Z x) (hy : aux_sym_1256.aux_sym_34 Z y) : aux_sym_1256.aux_sym_34 Z (x ⊞₂ y) := by
  intro g hg
  rw [aux_sym_5795, hx g hg, hy g hg]

theorem of_nnreal_lem_79 {Y : Type} [MulAction (↥auxDef_4947) Y] [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y]
    [IsIsometricSMul (↥auxDef_4947) Y] [SMulCommClass (↥auxDef_4947) ℝ≥0 Y] {Γ : Type} {Z : aux_sym_1797 → Γ} {x : Y}
    (hx : aux_sym_1256.aux_sym_34 Z x) (c : ℝ≥0) : aux_sym_1256.aux_sym_34 Z (c • x) := by
  intro g hg
  rw [smul_comm g c x, hx g hg]

theorem aux_eq_lem_7773 {Γ : Type} (g : ↥auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 g⁻¹ (aux_decl_574 g Z) = Z := by
  funext ω
  simp [aux_decl_574, Equiv.Perm.inv_def]

theorem aux_lem_32210 {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, aux_sym_1797 → Γ j} (h : AuxNs2970 Z)
    {a b : ι} (hab : a ≠ b) : Indep (Z a) (Z b) := by
  obtain ⟨g, I, hd, hI⟩ := h.aux_lem_24768
  have h1 := (of_finset_lem_76 (hI a) (hI b) (hd hab)).aux_decl_574 g⁻¹
  rwa [aux_eq_lem_7773, aux_eq_lem_7773] at h1

theorem of_zmod_lem_261 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : ∀ α, aux_sym_1797 → ZMod (q α)} {P n : ℕ} [NeZero P] {aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod P}
    (h_step_16836 : AuxNs2909 (aux_sym_352 (fun ω α => X α ω) aux_sym_7418)) (α : σ) :
    AuxNs2909 (X α) ∧ AuxNs2909 (zmodDef_172 aux_sym_7418 α) ∧ Indep (X α) (zmodDef_172 aux_sym_7418 α) := by
  obtain ⟨hX, hW, hi⟩ := aux_sym_3104.mp h_step_16836
  have h_step_16388 : AuxNs2909 fun ω β => zmodDef_172 aux_sym_7418 β ω :=
    aux_sym_1069.aux_lem_17925 hW (Equiv.piComm fun (_ : Fin n) (_ : σ) => ZMod P)
  refine ⟨(aux_iff_lem_1763.mp hX).1 α, (aux_iff_lem_1763.mp h_step_16388).1 α, hi.mono (fun ω ω' h => congrFun h α) ?_⟩
  intro ω ω' h
  funext k
  simp only [zmodDef_172, h]

theorem of_zmod_lem_219 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : ∀ α, aux_sym_1797 → ZMod (q α)} {P n : ℕ} [NeZero P] {aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod P}
    (h_step_16836 : AuxNs2909 (aux_sym_352 (fun ω α => X α ω) aux_sym_7418)) (α : σ) :
    AuxNs2909 (fun ω k => aux_sym_4713 P (aux_sym_1850 (X α)) ω + zmodDef_172 aux_sym_7418 α ω k) ∧
      Indep (X α) (fun ω k => aux_sym_4713 P (aux_sym_1850 (X α)) ω + zmodDef_172 aux_sym_7418 α ω k) := by
  obtain ⟨_, h_step_42474, hi⟩ := of_zmod_lem_261 h_step_16836 α
  have h := Indep.aux_sym_4519 h_step_42474 hi.symm fun x => Equiv.addLeft (fun _ : Fin n => (((x.val : ℕ) : ℤ) : ZMod P))
  exact ⟨h.1, h.2.symm⟩

variable (w : AuxNs1686) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

omit [∀ α, NeZero (v α)] in
theorem of_zmod_lem_82 (S : ∀ α, (aux_sym_1797 → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α)) {X : ∀ α, aux_sym_1797 → ZMod (q α)}
    {P n : ℕ} [NeZero P] {aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod P} (h_step_16836 : AuxNs2909 (aux_sym_352 (fun ω α => X α ω) aux_sym_7418)) (β : σ) :
    aux_sym_1256.aux_sym_34 (aux_sym_352 (X β) (zmodDef_172 aux_sym_7418 β)) (zmodNnrealDef_30 w Ω v S X aux_sym_7418 β) := by
  obtain ⟨h_step_42629, h_step_39649, _⟩ := of_zmod_lem_261 h_step_16836 β
  have hB1 : auxDef_10189 (X β) (aux_sym_352 (X β) (zmodDef_172 aux_sym_7418 β)) := fun ω ω' h => congrArg Prod.fst h
  have aux_sym_4104 : auxDef_10189 (zmodDef_172 aux_sym_7418 β) (aux_sym_352 (X β) (zmodDef_172 aux_sym_7418 β)) := fun ω ω' h => congrArg Prod.snd h
  have aux_sym_8842 : auxDef_10189 (zmodDef_211 (Ω β) (v β) (X β)) (aux_sym_352 (X β) (zmodDef_172 aux_sym_7418 β)) := fun ω ω' h => by
    have h1 : X β ω = X β ω' := congrArg Prod.fst h
    simp only [zmodDef_211, h1]
  refine of_nnreal_lem_22 (of_nnreal_lem_22 (((hS β).aux_sym_35 h_step_42629).mono hB1) (of_nnreal_lem_79 ((aux_sym_9660 ?_).mono aux_sym_8842) _))
    ((aux_sym_9660 h_step_39649.1).mono aux_sym_4104)
  exact h_step_42629.1.aux_decl_1006 fun ω ω' h => by simp only [zmodDef_211, h]

omit [∀ α, NeZero (v α)] in
theorem finset_le_of_zmod_lem (S : ∀ α, (aux_sym_1797 → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    {X : ∀ α, aux_sym_1797 → ZMod (q α)} {P n : ℕ} [NeZero P] {aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod P}
    (h_step_16836 : AuxNs2909 (aux_sym_352 (fun ω α => X α ω) aux_sym_7418)) (α : σ) {Γ : Type} {Z : aux_sym_1797 → Γ}
    (aux_sym_5944 : auxDef_10189 Z (aux_sym_352 (X α) (zmodDef_172 aux_sym_7418 α))) :
    aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 Z) (zmodNnrealDef_30 w Ω v S X aux_sym_7418 α) ≤
      aux_sym_6129 (aux_sym_4518 Finset.univ (zmodNnrealDef_30 w Ω v S X aux_sym_7418)) (aux_sym_9505 w.A.toAuxStruct53 Z) := by
  rw [aux_sym_876 (aux_sym_4518 Finset.univ _)]
  refine le_trans (le_of_eq ?_) (sum_lem_175 _ _ _)
  rw [Finset.sum_eq_single α]
  · intro β _ hβ
    have hind : Indep (aux_sym_352 (X β) (zmodDef_172 aux_sym_7418 β)) Z :=
      (aux_lem_32210 (of_zmod_lem_73 h_step_16836) hβ).mono (fun _ _ h => h) aux_sym_5944
    rw [aux_sym_876]
    exact (aux_eq_zero_lem_205 hind (of_zmod_lem_82 w S hS h_step_16836 β)).2
  · intro h
    exact absurd (Finset.mem_univ α) h

omit [∀ α, NeZero (v α)] in
theorem log_le_of_zmod_lem_6 (S : ∀ α, (aux_sym_1797 → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α)) {X : ∀ α, aux_sym_1797 → ZMod (q α)}
    {P n : ℕ} [NeZero P] {aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod P} (h_step_16836 : AuxNs2909 (aux_sym_352 (fun ω α => X α ω) aux_sym_7418)) (α : σ) :
    ((n : ℝ) - 2) * Real.log P ≤
      aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 fun ω k => aux_sym_4713 P (aux_sym_1850 (X α)) ω + zmodDef_172 aux_sym_7418 α ω k) (zmodNnrealDef_30 w Ω v S X aux_sym_7418 α) := by
  obtain ⟨h_step_5195, h_step_42474, h_step_2644⟩ := of_zmod_lem_261 h_step_16836 α
  obtain ⟨_, hTi⟩ := of_zmod_lem_219 h_step_16836 α
  have h_step_39105 : auxDef_10189 (zmodDef_211 (Ω α) (v α) (X α)) (X α) := fun ω ω' h => by simp only [zmodDef_211, h]
  have h_step_37732 : auxDef_10189 (aux_sym_4713 P (aux_sym_1850 (X α))) (X α) := fun ω ω' h => by simp only [aux_sym_4713, aux_sym_1850, h]
  have h1 : aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 fun ω k => aux_sym_4713 P (aux_sym_1850 (X α)) ω + zmodDef_172 aux_sym_7418 α ω k) (S α (X α)) = 0 := by
    rw [aux_sym_876]
    exact (aux_eq_zero_lem_205 hTi ((hS α).aux_sym_35 h_step_5195)).2
  have h2 : aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 fun ω k => aux_sym_4713 P (aux_sym_1850 (X α)) ω + zmodDef_172 aux_sym_7418 α ω k)
      ((n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) = 0 := by
    rw [eq_of_nnreal_lem_359, (aux_sym_9780 (hTi.symm.mono (fun _ _ h => h) h_step_39105)).2, mul_zero]
  have h3 : ((n : ℝ) - 2) * Real.log P ≤ aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 fun ω k => aux_sym_4713 P (aux_sym_1850 (X α)) ω + zmodDef_172 aux_sym_7418 α ω k)
      (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_172 aux_sym_7418 α)) := by
    rw [aux_sym_876]
    exact log_le_of_zmod_lem_3 _ h_step_42474 (h_step_5195.1.aux_decl_1006 h_step_37732) (h_step_2644.symm.mono (fun _ _ h => h) h_step_37732)
  have h4 := aux_lem_27896 (aux_sym_9505 w.A.toAuxStruct53 fun ω k => aux_sym_4713 P (aux_sym_1850 (X α)) ω + zmodDef_172 aux_sym_7418 α ω k) (S α (X α))
    ((n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α)))
  have h5 := aux_lem_27896 (aux_sym_9505 w.A.toAuxStruct53 fun ω k => aux_sym_4713 P (aux_sym_1850 (X α)) ω + zmodDef_172 aux_sym_7418 α ω k)
    (S α (X α) ⊞₂ (n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_172 aux_sym_7418 α))
  unfold zmodNnrealDef_30
  linarith

theorem log_le_of_zmod_lem (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (aux_sym_1797 → ZMod (q α)) → w.A.M.F)
    {X : ∀ α, aux_sym_1797 → ZMod (q α)} {P n : ℕ} [NeZero P] {aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod P}
    (h_step_16836 : AuxNs2909 (aux_sym_352 (fun ω α => X α ω) aux_sym_7418)) (α : σ) {κ₁ : ℝ}
    (hpos : -κ₁ ≤ aux_sym_6129 (S α (X α)) (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α)))) :
    (n : ℝ) * Real.log (v α) - κ₁ ≤
      aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) (zmodNnrealDef_30 w Ω v S X aux_sym_7418 α) := by
  obtain ⟨h_step_5195, h_step_42474, h_step_2644⟩ := of_zmod_lem_261 h_step_16836 α
  have h_step_39105 : auxDef_10189 (zmodDef_211 (Ω α) (v α) (X α)) (X α) := fun ω ω' h => by simp only [zmodDef_211, h]
  have h_step_22935 := of_zmod_lem_274 (hq α) h_step_5195
  have hH : H (zmodDef_211 (Ω α) (v α) (X α)) = Real.log (v α) := by rw [h_step_22935.H, ZMod.card]
  have h1 := aux_sym_876 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) (S α (X α))
  have h2 : aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α)))
      ((n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) = n * Real.log (v α) := by
    rw [eq_of_nnreal_lem_359, aux_sym_2604, aux_eq_lem_12804 h_step_22935.1, hH]
    simp
  have h3 : aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_172 aux_sym_7418 α)) = 0 :=
    (aux_sym_9780 (h_step_2644.mono h_step_39105 (fun _ _ h => h))).2
  have h4 := aux_lem_27896 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) (S α (X α))
    ((n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α)))
  have h5 := aux_lem_27896 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α)))
    (S α (X α) ⊞₂ (n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_172 aux_sym_7418 α))
  unfold zmodNnrealDef_30
  linarith

omit [∀ α, NeZero (q α)] in
theorem nnreal_finset_of_zmod_lem_7 {K : Type} [Field K] (W : AuxStruct53 K) (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1)
    [∀ α, NeZero (q α)] (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, aux_sym_1797 → ZMod (q α)} {P n : ℕ} [NeZero P]
    {aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod P} (h_step_16836 : AuxNs2909 (aux_sym_352 (fun ω α => X α ω) aux_sym_7418)) (aux_sym_2891 : σ → ℝ≥0) :
    aux_sym_4646 W (zmodDef_287 P n Ω v X aux_sym_7418) (Sum.elim (fun p => 1 - aux_sym_2891 p.2) fun α => (n : ℝ≥0) * (1 - aux_sym_2891 α)) =
      aux_sym_4518 Finset.univ fun α => (1 - aux_sym_2891 α) • aux_sym_9505 W (fun ω k => aux_sym_4713 P (aux_sym_1850 (X α)) ω + zmodDef_172 aux_sym_7418 α ω k) ⊞₂
        ((n : ℝ≥0) * (1 - aux_sym_2891 α)) • aux_sym_9505 W (zmodDef_211 (Ω α) (v α) (X α)) := by
  obtain ⟨aux_sym_5944, -, -⟩ := of_zmod_lem_265 hq h_step_16836
  have hL := aux_sym_5944.1
  have key : ∀ α, aux_sym_4646 W (zmodDef_287 P n Ω v X aux_sym_7418) ((1 - aux_sym_2891 α) • ∑ k : Fin n, Pi.single (Sum.inl (k, α)) 1 +
      Pi.single (Sum.inr α) ((n : ℝ≥0) * (1 - aux_sym_2891 α))) =
      (1 - aux_sym_2891 α) • aux_sym_9505 W (fun ω k => aux_sym_4713 P (aux_sym_1850 (X α)) ω + zmodDef_172 aux_sym_7418 α ω k) ⊞₂
        ((n : ℝ≥0) * (1 - aux_sym_2891 α)) • aux_sym_9505 W (zmodDef_211 (Ω α) (v α) (X α)) := by
    intro α
    rw [aux_eq_lem_13344 W hK aux_sym_5944 hL, eq_of_nnreal_lem_318, eq_of_nnreal_lem_437,
      ← sum_eq_lem_546 W hK aux_sym_5944 hL (fun k : Fin n => Sum.inl (k, α)) (fun a b h => by simpa using h)]
    rfl
  simp_rw [← key]
  rw [sum_eq_of_nnreal_finset_lem_13 W hK aux_sym_5944 hL]
  congr 1
  funext i
  rcases i with ⟨k, β⟩ | β
  · simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl]
    rw [Finset.sum_eq_single β]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · simp [Finset.sum_apply, Pi.single_apply]

theorem log_nnreal_le_of_zmod_lem_4 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (aux_sym_1797 → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, AuxNs2909 X → (S α X).aux_sym_181 = 0) {X : ∀ α, aux_sym_1797 → ZMod (q α)} (P : Nat.Primes)
    {n : ℕ} (hn : 1 ≤ n) {aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod (P : ℕ)} (h_step_16836 : AuxNs2909 (aux_sym_352 (fun ω α => X α ω) aux_sym_7418))
    (aux_sym_2891 : σ → ℝ≥0) (hsi : ∀ α, aux_sym_2891 α ≤ 1) {T κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T)
    (hpos : ∀ α (Δ : Type) (Z : aux_sym_1797 → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ aux_sym_6129 (S α (X α)) (aux_sym_9505 w.A.toAuxStruct53 Z)) :
    ∑ α, (1 - (aux_sym_2891 α : ℝ)) * (((n : ℝ) - 2) * Real.log P + (n : ℝ) ^ 2 * Real.log (v α) - 2 * n * κ₁) ≤
      aux_sym_6129 (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ (zmodNnrealDef_30 w Ω v S X aux_sym_7418)))
        (aux_sym_4646 (w.A.res P) (zmodDef_287 (P : ℕ) n Ω v X aux_sym_7418)
          (Sum.elim (fun p => 1 - aux_sym_2891 p.2) fun α => (n : ℝ≥0) * (1 - aux_sym_2891 α))) := by
  classical
  have hK : ∃ a : aux_sym_7243 P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (aux_sym_7243 P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha⟩
  rw [nnreal_finset_of_zmod_lem_7 (w.A.res P) hK hq h_step_16836 aux_sym_2891]
  refine le_trans ?_ (sum_lem_175 _ _ _)
  refine Finset.sum_le_sum fun α _ => ?_
  obtain ⟨h_step_5195, _, _⟩ := of_zmod_lem_261 h_step_16836 α
  have h_step_44441 := (of_zmod_lem_219 h_step_16836 α).1.1
  have h_step_22935 := of_zmod_lem_274 (hq α) h_step_5195
  have h_step_15310 : auxDef_10189 (fun ω k => aux_sym_4713 (P : ℕ) (aux_sym_1850 (X α)) ω + zmodDef_172 aux_sym_7418 α ω k) (aux_sym_352 (X α) (zmodDef_172 aux_sym_7418 α)) :=
    fun ω ω' h => by
      have h1 : X α ω = X α ω' := congrArg Prod.fst h
      have h2 : zmodDef_172 aux_sym_7418 α ω = zmodDef_172 aux_sym_7418 α ω' := congrArg Prod.snd h
      simp only [aux_sym_4713, aux_sym_1850, h1, h2]
  have h_step_14523 : auxDef_10189 (zmodDef_211 (Ω α) (v α) (X α)) (aux_sym_352 (X α) (zmodDef_172 aux_sym_7418 α)) := fun ω ω' h => by
    have h1 : X α ω = X α ω' := congrArg Prod.fst h
    simp only [zmodDef_211, h1]
  have h_step_37996 : H (zmodDef_211 (Ω α) (v α) (X α)) ≤ T := by
    rw [h_step_22935.H, ZMod.card]
    refine le_trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))) ?_) (hT α)
    have h_step_54887 : 1 ≤ Ω α := by
      rcases Nat.eq_zero_or_pos (Ω α) with h | h
      · exact absurd (by rw [hq α, h, zero_mul]) (NeZero.ne (q α))
      · exact h
    have hP : 1 ≤ (P : ℕ) := P.2.one_lt.le
    have : v α ≤ (P : ℕ) * q α := by
      rw [hq α]
      calc v α ≤ Ω α * v α := Nat.le_mul_of_pos_left _ h_step_54887
        _ ≤ (P : ℕ) * (Ω α * v α) := Nat.le_mul_of_pos_left _ hP
    exact_mod_cast this
  have aux_sym_799 := aux_le_lem_10045 w P (aux_sym_4518 Finset.univ (zmodNnrealDef_30 w Ω v S X aux_sym_7418))
    (aux_sym_9505 w.A.toAuxStruct53 fun ω k => aux_sym_4713 (P : ℕ) (aux_sym_1850 (X α)) ω + zmodDef_172 aux_sym_7418 α ω k)
  have aux_sym_4050 := aux_le_lem_10045 w P (aux_sym_4518 Finset.univ (zmodNnrealDef_30 w Ω v S X aux_sym_7418))
    (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α)))
  rw [aux_eq_lem_11707 w P h_step_44441] at aux_sym_799
  rw [aux_eq_lem_11707 w P h_step_22935.1] at aux_sym_4050
  have hb1 := finset_le_of_zmod_lem w (Ω := Ω) (v := v) S hS h_step_16836 α h_step_15310
  have hb2 := finset_le_of_zmod_lem w (Ω := Ω) (v := v) S hS h_step_16836 α h_step_14523
  have hc1 := log_le_of_zmod_lem_6 w (Ω := Ω) (v := v) S hS h_step_16836 α
  have aux_sym_514 := log_le_of_zmod_lem w hq S h_step_16836 α (n := n) (aux_sym_7418 := aux_sym_7418) (hpos α _ _ h_step_22935.1 h_step_37996)
  have hb := aux_lem_27896 (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ (zmodNnrealDef_30 w Ω v S X aux_sym_7418)))
    ((1 - aux_sym_2891 α) • aux_sym_9505 (w.A.res P) fun ω k => aux_sym_4713 (P : ℕ) (aux_sym_1850 (X α)) ω + zmodDef_172 aux_sym_7418 α ω k)
    (((n : ℝ≥0) * (1 - aux_sym_2891 α)) • aux_sym_9505 (w.A.res P) (zmodDef_211 (Ω α) (v α) (X α)))
  rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359] at hb
  refine le_trans ?_ hb
  have hs : ((1 - aux_sym_2891 α : ℝ≥0) : ℝ) = 1 - (aux_sym_2891 α : ℝ) := by rw [NNReal.coe_sub (hsi α), NNReal.coe_one]
  have aux_sym_4074 : (((n : ℝ≥0) * (1 - aux_sym_2891 α) : ℝ≥0) : ℝ) = n * (1 - (aux_sym_2891 α : ℝ)) := by
    rw [NNReal.coe_mul, hs, NNReal.coe_natCast]
  rw [hs, aux_sym_4074]
  have h0 : 0 ≤ 1 - (aux_sym_2891 α : ℝ) := sub_nonneg.mpr (by exact_mod_cast hsi α)
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 := mul_le_mul_of_nonneg_left (le_trans hc1 (le_trans hb1 aux_sym_799)) h0
  have e2 := mul_le_mul_of_nonneg_left (le_trans aux_sym_514 (le_trans hb2 aux_sym_4050)) (mul_nonneg aux_sym_1930 h0)
  have aux_sym_7858 := mul_nonneg (mul_nonneg h0 aux_sym_1930) hκ₁
  nlinarith

end aux_sym_9833.AuxNs1182
