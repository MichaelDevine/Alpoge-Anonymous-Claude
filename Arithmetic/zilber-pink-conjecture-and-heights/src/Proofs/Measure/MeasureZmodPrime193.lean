module
public import Proofs.Measure.MeasurableMeasureZmod65
public import Proofs.Measure.MeasureZmodPrime165
public import Proofs.Measure.MeasureFilterDist22
import Proofs.Measure.MeasureMatrixRingHom5
import Proofs.Measure.MeasureMatrixZmodEq21

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : aux_sym_1797 → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}


private theorem of_zmod_lem_213 {E E' : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E E')) :
    AuxNs2909 (aux_sym_352 (fun ω => E ω + E' ω) E') ∧ AuxNs2909 (aux_sym_352 E fun ω => -(E ω + E' ω)) := by
  refine ⟨AuxNs2796.aux_lem_3356 hE, ?_⟩
  have hf : Function.Involutive (fun x : ZMod (p ^ n) × ZMod (p ^ n) => (x.1, -(x.1 + x.2))) := by
    intro x
    ext <;> simp
  have h := AuxNs2796.aux_lem_29502 hE hf.bijective
  convert h using 1
  funext ω
  rfl

private theorem of_nnreal_lem_193 (ha : AuxNs5949 n a) (θ : ℝ≥0) : AuxNs5949 n (fun i μ => min (a i μ) θ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨B, fun m μ => (min_le_left _ _).trans (hB m μ)⟩,
    fun m μ => min_le_min_right _ (hd m μ), fun m hm' => ?_⟩
  funext μ
  simp [hz m hm']

private theorem of_nnreal_lem_134 (ha : AuxNs5949 n a) (θ : ℝ≥0) : AuxNs5949 n (fun i μ => a i μ - θ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hd m μ) θ, fun m hm' => ?_⟩
  funext μ
  simp [hz m hm']

private theorem eq_of_nnreal_lem_390 (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    ((fun i μ => min (a i μ) θ) + fun i μ => a i μ - θ) = a := by
  funext i μ
  simp only [Pi.add_apply]
  rcases le_total (a i μ) θ with h | h
  · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

private theorem of_nnreal_lem_63 (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    aux_decl_156 p n (fun i μ => min (a i μ) θ) (fun i μ => a i μ - θ) =
      (θ : ℝ) * aux_sym_127 p n (fun i μ => a i μ - θ) := by
  simp only [aux_decl_156, aux_sym_127, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [aux_sym_4249.AuxNs4096.integralPrimeNnrealDef, aux_sym_4249.AuxNs4096.integralPrimeNnrealDef_3]
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [aux_sym_9833.aux_sym_23, Set.indicator]
  split_ifs
  · rcases le_total (a i μ) θ with h | h
    · simp [tsub_eq_zero_of_le h]
    · simp [min_eq_right h]
  · simp

omit [W.IsDense] in
private theorem eq_of_zmod_lem_290 (E E' : aux_sym_1797 → ZMod (p ^ n)) :
    aux_sym_9505 W (fun ω => E ω + -(E ω + E' ω)) = aux_sym_9505 W E' := by
  have h : (fun ω => E ω + -(E ω + E' ω)) = fun ω => -E' ω := funext fun ω => by abel
  rw [h]
  exact aux_eq_lem_12077 (fun ω ω' hω => by simp [hω]) (fun ω ω' hω => by simpa using hω)

private theorem aux_lem_29263 {A B C aux_sym_4569 aux_sym_5889 gy aux_sym_4537 my f f' t u : ℝ} (h1 : A + t * (aux_sym_4537 + t * f) ≤ B)
    (h2 : aux_sym_5889 + t * aux_sym_4537 + (u ^ 2 * f' + u * my) + C ≤ A) (h3 : u * my + aux_sym_4569 ≤ C) (h4 : gy ≤ aux_sym_4569) :
    aux_sym_5889 + t ^ 2 * f + 2 * t * aux_sym_4537 + (gy + u ^ 2 * f' + 2 * u * my) ≤ B := by
  nlinarith

private theorem aux_le_lem_1134 {l r d : ℝ} (_hd : 0 ≤ d) (h1 : l ≤ r) (h2 : r ≤ (l + r - d ^ 2) / 2) : d ≤ 0 := by
  nlinarith

private theorem eq_zero_of_zmod_lem_9 {τ : Type} [Fintype τ] [DecidableEq τ] {G : aux_sym_1797 → τ → ZMod (p ^ n)} (hG : AuxNs2909 G) :
    ∃ ℒ : Set W.M.F, AuxNs938 ℒ ∧ (∀ α x, Cone (S.aux_sym_1281 n (fun ω => G ω α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, AuxNs3846 x ∧ aux_sym_34 G x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.aux_sym_1281 n (fun ω => G ω α)) x → Cone (S.aux_sym_1281 n (fun ω => G ω α')) x' →
        aux_sym_6129 x x' = 0 :=
  S.eq_zero_of_zmod_lem_25 (E := fun α ω => G ω α) hG

omit [W.IsDense] in
private theorem aux_lem_30377 {τ : Type} [Fintype τ] [DecidableEq τ] {G : aux_sym_1797 → τ → ZMod (p ^ n)} (hG : AuxNs2909 G)
    (α : τ) : AuxNs2909 fun ω => G ω α :=
  ((aux_iff_lem_1763 (E := fun α ω => G ω α)).1 hG).1 α

private def zmodDef_57 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) where
  toFun q := Sum.elim (q.1 + q.2) q.2
  invFun f := (fun α => f (Sum.inl α) - f (Sum.inr α), fun α => f (Sum.inr α))
  left_inv q := by ext <;> simp
  right_inv f := by ext (_ | _) <;> simp

private def aux_sym_1903 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) :=
  (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm

private def zmodDef_98 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n) × ZMod (p ^ n)) where
  toFun q α := (q.1 α, q.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [W.IsDense] in
private theorem of_zmod_lem_210 {E E' : aux_sym_1797 → σ → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 E E')) (α : σ) :
    AuxNs2909 (aux_sym_352 (fun ω => E ω α) fun ω => E' ω α) :=
  h.comp (aux_lem_30302 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

theorem aux_sym_5493 (ha : AuxNs5949 n a) {θ T : ℝ≥0} (hT : ∀ μ ∈ aux_decl_165 p, a 0 μ ≤ T) {E' : aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 (aux_sym_352 E E')) :
    (zmodPrimeNnrealDef_6 S n a (fun ω => E ω + E' ω) ⊞₂ θ • aux_sym_9505 W E') ⊞₂ T • aux_sym_9505 W E =
      (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • aux_sym_9505 W E) ⊞₂
        (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • aux_sym_9505 W E') := by
  obtain ⟨hpX, h_step_13302⟩ := of_zmod_lem_213 hE
  have h_step_13346 := of_nnreal_lem_193 ha θ
  have h_step_19321 := of_nnreal_lem_134 ha θ
  have aux_sym_1326 : AuxNs2909 E := hE.aux_decl_90
  have h_step_8013 : AuxNs2909 E' := hE.snd
  have h_step_15480 : AuxNs2909 (fun ω => E ω + E' ω) := hpX.aux_decl_90
  have h_step_30314 : Indep E E' := hE.aux_lem_150
  have h_step_53294 : Indep (fun ω => E ω + E' ω) E' := hpX.aux_lem_150
  have h_step_46425 : AuxNs3846 (aux_sym_9505 W E) := aux_lem_13361 aux_sym_1326.1
  have aux_sym_5389 : aux_sym_34 E (aux_sym_9505 W E) := aux_sym_9660 aux_sym_1326.1
  have h_step_3430 : AuxNs3846 (aux_sym_9505 W E') := aux_lem_13361 h_step_8013.1
  have h_step_25296 : aux_sym_34 E' (aux_sym_9505 W E') := aux_sym_9660 h_step_8013.1
  have aux_sym_8599 := aux_lem_5172 (X := W.M.F) (fun ω => E ω + E' ω)
  have aux_sym_9789 := aux_lem_5172 (X := W.M.F) E
  have h_step_31983 := aux_lem_5172 (X := W.M.F) E'
  have h_step_7817 : aux_sym_34 E (T • aux_sym_9505 W E) := aux_sym_9789.1.smul T _ aux_sym_5389
  have h_step_47713 : aux_sym_34 E' (θ • aux_sym_9505 W E') := h_step_31983.1.smul θ _ h_step_25296
  have hxE := And.intro ((aux_sym_460 S h_step_13346).aux_sym_3123 E aux_sym_1326) ((aux_sym_460 S h_step_13346).eqv.aux_sym_35 aux_sym_1326)
  have h_step_51427 := And.intro ((aux_sym_460 S h_step_13346).aux_sym_3123 _ h_step_15480) ((aux_sym_460 S h_step_13346).eqv.aux_sym_35 h_step_15480)
  have h_step_44705 := And.intro ((aux_sym_460 S h_step_19321).aux_sym_3123 _ h_step_15480) ((aux_sym_460 S h_step_19321).eqv.aux_sym_35 h_step_15480)
  have h_step_50535 := And.intro ((aux_sym_460 S h_step_19321).aux_sym_3123 E' h_step_8013) ((aux_sym_460 S h_step_19321).eqv.aux_sym_35 h_step_8013)
  have h_step_51493 : AuxNs3846 (zmodPrimeNnrealDef_6 S n a fun ω => E ω + E' ω) := (aux_sym_460 S ha).aux_sym_3123 _ h_step_15480
  have aux_sym_10862 : aux_sym_4249.AuxNs4096.Cone (S.aux_sym_1281 n E) (aux_sym_9505 W E) := aux_sym_4249.AuxNs4096.Cone.gen (Or.inr (Or.inr rfl))
  have h_step_24144 : aux_sym_4249.AuxNs4096.Cone (S.aux_sym_1281 n E') (aux_sym_9505 W E') := aux_sym_4249.AuxNs4096.Cone.gen (Or.inr (Or.inr rfl))
  have h_step_15056 := (S.aux_lem_5543 aux_sym_1326).2 _ (aux_sym_4249.AuxNs4096.Cone.box (aux_sym_6999 S h_step_13346) (aux_sym_4249.AuxNs4096.Cone.smul T aux_sym_10862))
  have h_step_4533 := (S.aux_lem_5543 aux_sym_1326).2 _
    (aux_sym_4249.AuxNs4096.Cone.box (aux_sym_4249.AuxNs4096.Cone.box (aux_sym_6999 S h_step_13346) (aux_sym_4249.AuxNs4096.Cone.smul T aux_sym_10862)) (aux_sym_6999 S h_step_13346))
  have h_step_43417 := (S.aux_lem_5543 h_step_8013).2 _
    (aux_sym_4249.AuxNs4096.Cone.box (aux_sym_6999 S h_step_19321 (E := E')) (aux_sym_4249.AuxNs4096.Cone.smul θ h_step_24144))
  have aux_sym_5369 : zmodPrimeNnrealDef_6 S n a (fun ω => E ω + E' ω) =
      zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) (fun ω => E ω + E' ω) ⊞₂
        zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) := by
    have h := aux_eq_lem_14879 S h_step_13346 h_step_19321 h_step_15480
    rwa [eq_of_nnreal_lem_390] at h
  have aux_sym_4354 : zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) (fun ω => E ω + E' ω) ⊞₂ θ • aux_sym_9505 W E' =
      zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • aux_sym_9505 W E' :=
    eq_of_zmod_nnreal_lem_49 S id h_step_13346 (fun μ _ => min_le_right _ _) aux_sym_1326 h_step_30314
  have aux_sym_10335 : zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • aux_sym_9505 W E =
      zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E' ⊞₂ T • aux_sym_9505 W E := by
    have h := eq_of_zmod_nnreal_lem_49 S id h_step_19321 (ϱ := T) (fun μ hμ => tsub_le_self.trans (hT μ hμ)) h_step_8013 h_step_30314.symm
    have hX : (fun ω => E' ω + id (E ω)) = fun ω => E ω + E' ω := funext fun ω => add_comm _ _
    rwa [hX] at h
  have aux_sym_4995 : aux_decl_921 E (zmodPrimeNnrealDef_6 S n a (fun ω => E ω + E' ω) ⊞₂ θ • aux_sym_9505 W E') =
      zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E := by
    have h := eq_of_nnreal_lem_159 (W := W) (aux_sym_460 S ha).eqv θ h_step_13302
    rw [eq_of_nnreal_lem_286 S ha θ aux_sym_1326, aux_eq_lem_3254 S ha h_step_15480, eq_of_zmod_lem_290] at h
    exact h.symm
  have aux_sym_3149 : aux_sym_6129 (zmodPrimeNnrealDef_6 S n a (fun ω => E ω + E' ω) ⊞₂ θ • aux_sym_9505 W E') (aux_sym_9505 W E) ≤
      aux_sym_6129 (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E) (aux_sym_9505 W E) := by
    rw [← aux_sym_4995]
    exact (dist_le_lem_121 aux_sym_9789.1 aux_sym_9789.2 _).2.2.1 _ aux_sym_5389
  have Hp : zmodPrimeNnrealDef_6 S n a (fun ω => E ω + E' ω) ⊞₂ θ • aux_sym_9505 W E' =
      (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • aux_sym_9505 W E') ⊞₂
        zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) := by
    have h := (dist_eq_lem_155 h_step_53294 h_step_51427.1 h_step_44705.1 (by rw [← aux_sym_5369]; exact h_step_51493) h_step_51427.2 h_step_44705.2 h_step_47713 h_step_31983.1.zero).2.2
    rw [aux_sym_4274, aux_sym_4274] at h
    rw [aux_sym_5369, ← h, aux_sym_4354]
  have aux_sym_7051 : (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • aux_sym_9505 W E) ⊞₂
        (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • aux_sym_9505 W E') =
      (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • aux_sym_9505 W E') ⊞₂
        (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • aux_sym_9505 W E) := by
    have h := (dist_eq_lem_155 h_step_30314 hxE.1 (h_step_46425.smul T) h_step_15056.1 hxE.2 h_step_7817 h_step_47713 h_step_50535.2).2.2
    rw [aux_sym_7494 (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E'), ← h, aux_sym_7494 (T • aux_sym_9505 W E), aux_sym_10335]

  have h_step_37500 := (S.aux_lem_5543 aux_sym_1326).1
  have h_step_7734 := (S.aux_lem_5543 h_step_8013).1
  have h_step_16926 : zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ∈ {z | aux_sym_4249.AuxNs4096.Cone (S.aux_sym_1281 n E) z} := aux_sym_6999 S h_step_13346
  have h_step_15665 : T • aux_sym_9505 W E ∈ {z | aux_sym_4249.AuxNs4096.Cone (S.aux_sym_1281 n E) z} := aux_sym_4249.AuxNs4096.Cone.smul T aux_sym_10862
  have mF : aux_sym_9505 W E ∈ {z | aux_sym_4249.AuxNs4096.Cone (S.aux_sym_1281 n E) z} := aux_sym_10862
  have h_step_53853 : zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E' ∈ {z | aux_sym_4249.AuxNs4096.Cone (S.aux_sym_1281 n E') z} := aux_sym_6999 S h_step_19321 (E := E')
  have h_step_19469 : θ • aux_sym_9505 W E' ∈ {z | aux_sym_4249.AuxNs4096.Cone (S.aux_sym_1281 n E') z} := aux_sym_4249.AuxNs4096.Cone.smul θ h_step_24144
  have e1 : aux_sym_2804 (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E) ^ 2 = aux_decl_156 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) := by rw [← aux_sym_2604, aux_eq_lem_13245 S h_step_13346 h_step_13346 aux_sym_1326]
  have e2 : aux_sym_2804 (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ^ 2 = aux_decl_156 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by rw [← aux_sym_2604, aux_eq_lem_13245 S h_step_19321 h_step_19321 h_step_15480]
  have h_step_21217 : aux_sym_2804 (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E') ^ 2 = aux_decl_156 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by rw [← aux_sym_2604, aux_eq_lem_13245 S h_step_19321 h_step_19321 h_step_8013]
  have aux_sym_7858 : aux_sym_6129 (aux_sym_9505 W E) (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E) = aux_sym_127 p n (fun i μ => min (a i μ) θ) := aux_eq_lem_10408 S h_step_13346 aux_sym_1326
  have aux_sym_755 : aux_sym_6129 (aux_sym_9505 W E') (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E') = aux_sym_127 p n (fun i μ => a i μ - θ) := aux_eq_lem_10408 S h_step_19321 h_step_8013
  have aux_sym_6595 : aux_sym_6129 (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E) (aux_sym_9505 W E') = 0 := by
    simpa using AuxNs2796.aux_eq_lem_7479 h_step_30314 hxE.1 hxE.2 h_step_31983.1.zero h_step_25296
  have aux_sym_8197 : aux_sym_6129 (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • aux_sym_9505 W E') (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) = (θ : ℝ) * aux_sym_127 p n (fun i μ => a i μ - θ) := by
    rw [← aux_sym_4354, aux_sym_7494, AuxNs2796.aux_eq_lem_7479 h_step_53294.symm (h_step_3430.smul θ) h_step_47713 h_step_51427.2 h_step_44705.2, aux_eq_lem_13245 S h_step_13346 h_step_19321 h_step_15480,
      of_nnreal_lem_63]
  have h_step_33036 : aux_sym_6129 (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • aux_sym_9505 W E) (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • aux_sym_9505 W E') = 0 := by
    simpa using AuxNs2796.aux_eq_lem_7479 h_step_30314 h_step_15056.1 h_step_15056.2 h_step_31983.1.zero h_step_43417.2
  have aux_sym_8291 : aux_sym_6129 ((zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • aux_sym_9505 W E) ⊞₂ (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • aux_sym_9505 W E')) (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • aux_sym_9505 W E') = aux_sym_6129 (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • aux_sym_9505 W E) (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E) + aux_sym_6129 (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • aux_sym_9505 W E') (θ • aux_sym_9505 W E') :=
    (dist_eq_lem_155 h_step_30314 h_step_15056.1 hxE.1 h_step_4533.1 h_step_15056.2 hxE.2 h_step_43417.2 h_step_47713).2.1
  have aux_sym_1340 : aux_sym_6129 (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • aux_sym_9505 W E) (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E) = aux_decl_156 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) * aux_sym_127 p n (fun i μ => min (a i μ) θ) := by
    rw [aux_sym_876, h_step_37500.add _ h_step_16926 _ h_step_15665 _ h_step_16926, aux_sym_2604, e1, eq_of_nnreal_lem_359, aux_sym_876, aux_sym_7858]
  have aux_sym_10327 : aux_sym_6129 (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • aux_sym_9505 W E') (θ • aux_sym_9505 W E') = (θ : ℝ) ^ 2 * aux_sym_2804 (aux_sym_9505 W E') ^ 2 + (θ : ℝ) * aux_sym_127 p n (fun i μ => a i μ - θ) := by
    rw [aux_sym_876, h_step_7734.add _ h_step_53853 _ h_step_19469 _ h_step_19469, aux_sym_1725, aux_sym_755, aux_sym_3973, aux_sym_2604]
    ring
  have h_step_19138 : aux_decl_156 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) ≤ aux_sym_6129 (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • aux_sym_9505 W E) := by
    have h1 := aux_lem_27896 (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • aux_sym_9505 W E)
    have h2 : 0 ≤ aux_sym_6129 (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • aux_sym_9505 W E) := by
      rw [eq_of_nnreal_lem_359]
      exact mul_nonneg T.2 (aux_lem_3482 S h_step_19321 h_step_15480 (aux_sym_34.aux_lem_32935 aux_sym_5389 aux_sym_1326.1))
    rw [aux_sym_2604, e2] at h1
    linarith
  have h_step_46467 : aux_sym_6129 ((zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • aux_sym_9505 W E) ⊞₂ (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • aux_sym_9505 W E')) (aux_sym_9505 W E) = aux_sym_127 p n (fun i μ => min (a i μ) θ) + (T : ℝ) * aux_sym_2804 (aux_sym_9505 W E) ^ 2 := by
    rw [aux_sym_7494, AuxNs2796.aux_eq_lem_7479 h_step_30314.symm h_step_43417.1 h_step_43417.2 h_step_15056.2 aux_sym_5389, aux_sym_876, h_step_37500.add _ h_step_16926 _ h_step_15665 _ mF, aux_sym_7858,
      eq_of_nnreal_lem_359, aux_sym_2604]
  have n1 : aux_sym_2804 (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • aux_sym_9505 W E) ^ 2 = aux_decl_156 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) ^ 2 * aux_sym_2804 (aux_sym_9505 W E) ^ 2 + 2 * (T : ℝ) * aux_sym_127 p n (fun i μ => min (a i μ) θ) := by
    rw [aux_eq_lem_15214, e1, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876, aux_sym_7858]
    ring
  have aux_sym_6544 : aux_sym_2804 (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • aux_sym_9505 W E') ^ 2 = aux_decl_156 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + (θ : ℝ) ^ 2 * aux_sym_2804 (aux_sym_9505 W E') ^ 2 + 2 * (θ : ℝ) * aux_sym_127 p n (fun i μ => a i μ - θ) := by
    rw [aux_eq_lem_15214, h_step_21217, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876, aux_sym_755]
    ring
  have nR : aux_sym_2804 ((zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • aux_sym_9505 W E) ⊞₂ (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • aux_sym_9505 W E')) ^ 2 = aux_decl_156 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) ^ 2 * aux_sym_2804 (aux_sym_9505 W E) ^ 2 + 2 * (T : ℝ) * aux_sym_127 p n (fun i μ => min (a i μ) θ) +
      (aux_decl_156 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + (θ : ℝ) ^ 2 * aux_sym_2804 (aux_sym_9505 W E') ^ 2 + 2 * (θ : ℝ) * aux_sym_127 p n (fun i μ => a i μ - θ)) := by
    rw [aux_eq_lem_15214, n1, aux_sym_6544, h_step_33036]
    ring
  have aux_sym_9071 : aux_sym_2804 (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • aux_sym_9505 W E') ^ 2 = aux_decl_156 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (θ : ℝ) ^ 2 * aux_sym_2804 (aux_sym_9505 W E') ^ 2 := by
    rw [aux_eq_lem_15214, e1, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_6595]
    ring
  have aux_sym_1186 : aux_sym_2804 ((zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • aux_sym_9505 W E') ⊞₂ zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ^ 2 = aux_decl_156 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (θ : ℝ) ^ 2 * aux_sym_2804 (aux_sym_9505 W E') ^ 2 + aux_decl_156 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + 2 * ((θ : ℝ) * aux_sym_127 p n (fun i μ => a i μ - θ)) := by
    rw [aux_eq_lem_15214, aux_sym_9071, e2, aux_sym_8197]
  have h_step_40693 : aux_sym_6129 ((zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • aux_sym_9505 W E') ⊞₂ zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (aux_sym_9505 W E) ≤ aux_sym_127 p n (fun i μ => min (a i μ) θ) := by
    rw [← Hp]
    exact aux_sym_3149.trans (by rw [aux_sym_876, aux_sym_7858])
  have aux_sym_7517 : aux_sym_2804 (((zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • aux_sym_9505 W E') ⊞₂ zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • aux_sym_9505 W E) ^ 2 ≤ aux_sym_2804 ((zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • aux_sym_9505 W E) ⊞₂ (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • aux_sym_9505 W E')) ^ 2 := by
    rw [aux_eq_lem_15214, aux_sym_1186, aux_eq_lem_14871, eq_of_nnreal_lem_359, nR]
    nlinarith [mul_le_mul_of_nonneg_left h_step_40693 T.2]
  have h_step_673 : aux_sym_2804 ((zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • aux_sym_9505 W E) ⊞₂ (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • aux_sym_9505 W E')) ^ 2 ≤ aux_sym_6129 (((zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • aux_sym_9505 W E') ⊞₂ zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • aux_sym_9505 W E) ((zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • aux_sym_9505 W E) ⊞₂ (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • aux_sym_9505 W E')) := by
    have h1 := aux_lem_27896 ((zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • aux_sym_9505 W E) ⊞₂ (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • aux_sym_9505 W E')) ((zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • aux_sym_9505 W E') ⊞₂ zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • aux_sym_9505 W E)
    have h2 := aux_lem_27896 ((zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • aux_sym_9505 W E) ⊞₂ (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • aux_sym_9505 W E')) (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • aux_sym_9505 W E') (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω))
    have h3 := aux_lem_27896 (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • aux_sym_9505 W E') (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • aux_sym_9505 W E)
    rw [← aux_sym_7051] at h3
    rw [eq_of_nnreal_lem_359, h_step_46467] at h1
    rw [aux_sym_8291, aux_sym_1340, aux_sym_10327] at h2
    rw [aux_sym_876 (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • aux_sym_9505 W E'), aux_sym_8197] at h3
    rw [aux_sym_876 (((zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • aux_sym_9505 W E') ⊞₂ zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • aux_sym_9505 W E), nR]
    rw [aux_sym_876 ((zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • aux_sym_9505 W E) ⊞₂ (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • aux_sym_9505 W E')) (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω))] at h2
    exact aux_lem_29263 h1 h2 h3 h_step_19138
  rw [Hp]
  refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  unfold aux_sym_6129 at h_step_673
  exact aux_le_lem_1134 dist_nonneg aux_sym_7517 h_step_673

theorem of_zmod_nnreal_lem_44 (hA : ∀ α, AuxNs5949 n (A α)) {θ T : ℝ≥0} (hT : ∀ α, ∀ μ ∈ aux_decl_165 p, A α 0 μ ≤ T)
    {F F' : aux_sym_1797 → σ → ZMod (p ^ n)} (hF : AuxNs2909 (aux_sym_352 F F')) :
    (aux_decl_413 S n A (fun ω => F ω + F' ω) ⊞₂ θ • aux_sym_9505 W F') ⊞₂ T • aux_sym_9505 W F =
      (aux_decl_413 S n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • aux_sym_9505 W F) ⊞₂
        (aux_decl_413 S n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • aux_sym_9505 W F') := by
  classical
  have aux_sym_6147 : AuxNs2909 F := hF.comp (aux_lem_30302 (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    fun x => ⟨(x, 0), rfl⟩)
  have h_step_25398 : AuxNs2909 F' := hF.comp (aux_lem_30302 (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    fun x => ⟨(0, x), rfl⟩)
  have h_step_22128 : AuxNs2909 fun ω => zmodDef_57 (F ω, F' ω) := hF.comp (aux_lem_18682 zmodDef_57)
  have h_step_11457 : AuxNs2909 fun ω => aux_sym_1903 (F ω, F' ω) := hF.comp (aux_lem_18682 aux_sym_1903)
  have h_step_17011 : AuxNs2909 fun ω => zmodDef_98 (F ω, F' ω) := hF.comp (aux_lem_18682 zmodDef_98)
  have h_step_23585 : AuxNs2970 (fun α ω => (F ω α, F' ω α)) :=
    ((aux_iff_lem_1763 (E := fun α ω => (F ω α, F' ω α))).1 h_step_17011).2
  obtain ⟨ℒ, h_step_50765, hmem, hN, -⟩ := eq_zero_of_zmod_lem_9 S h_step_22128
  obtain ⟨ℒ', h_step_17456, h_step_25680, hN', -⟩ := eq_zero_of_zmod_lem_9 S h_step_11457
  have h_step_15480 : ∀ α, AuxNs2909 fun ω => F ω α + F' ω α := fun α => aux_lem_30377 h_step_22128 (Sum.inl α)
  have h_step_34799 : ∀ α, AuxNs2909 fun ω => F ω α := fun α => aux_lem_30377 aux_sym_6147 α
  have h_step_32455 : ∀ α, AuxNs2909 fun ω => F' ω α := fun α => aux_lem_30377 h_step_25398 α
  have h_step_39879 : aux_sym_9505 W F = aux_sym_4518 Finset.univ fun α => aux_sym_9505 W fun ω => F ω α :=
    eq_of_finset_lem_384 (e := fun α ω => F ω α) aux_sym_6147 Finset.univ fun ω ω' => by simp [funext_iff]
  have h_step_16394 : aux_sym_9505 W F' = aux_sym_4518 Finset.univ fun α => aux_sym_9505 W fun ω => F' ω α :=
    eq_of_finset_lem_384 (e := fun α ω => F' ω α) h_step_25398 Finset.univ fun ω ω' => by simp [funext_iff]
  have aux_sym_1718 : ∀ α, zmodPrimeNnrealDef_6 S n (A α) (fun ω => F ω α + F' ω α) ∈ ℒ := fun α =>
    hmem (Sum.inl α) _ (aux_sym_6999 S (hA α))
  have h_step_49861 : ∀ α, θ • aux_sym_9505 W (fun ω => F' ω α) ∈ ℒ := fun α =>
    h_step_50765.smul θ _ (hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have aux_sym_9701 : ∀ α, zmodPrimeNnrealDef_6 S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ∈ ℒ' := fun α =>
    h_step_25680 (Sum.inl α) _ (aux_sym_6999 S (of_nnreal_lem_193 (hA α) θ))
  have aux_sym_4469 : ∀ α, T • aux_sym_9505 W (fun ω => F ω α) ∈ ℒ' := fun α =>
    h_step_17456.smul T _ (h_step_25680 (Sum.inl α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have aux_sym_2765 : ∀ α, zmodPrimeNnrealDef_6 S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ∈ ℒ' := fun α =>
    h_step_25680 (Sum.inr α) _ (aux_sym_6999 S (of_nnreal_lem_134 (hA α) θ))
  have h_step_33109 : ∀ α, θ • aux_sym_9505 W (fun ω => F' ω α) ∈ ℒ' := fun α =>
    h_step_17456.smul θ _ (h_step_25680 (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have hL : ∀ α, (zmodPrimeNnrealDef_6 S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • aux_sym_9505 W (fun ω => F' ω α)) ⊞₂
        T • aux_sym_9505 W (fun ω => F ω α) =
      (zmodPrimeNnrealDef_6 S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ⊞₂ T • aux_sym_9505 W (fun ω => F ω α)) ⊞₂
        (zmodPrimeNnrealDef_6 S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ⊞₂ θ • aux_sym_9505 W (fun ω => F' ω α)) := fun α =>
    aux_sym_5493 S (E := fun ω => F ω α) (E' := fun ω => F' ω α) (hA α) (hT α) (of_zmod_lem_210 hF α)
  have h_step_49173 : ∀ α, auxDef_10189 (fun ω => F ω α + F' ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact congrArg₂ (· + ·) h.1 h.2
  have h_step_16463 : ∀ α, auxDef_10189 (fun ω => F ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.1
  have h_step_16582 : ∀ α, auxDef_10189 (fun ω => F' ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.2
  have hx : ∀ α, AuxNs3846 (zmodPrimeNnrealDef_6 S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • aux_sym_9505 W (fun ω => F' ω α)) ∧
      aux_sym_34 (fun ω => (F ω α, F' ω α))
        (zmodPrimeNnrealDef_6 S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • aux_sym_9505 W (fun ω => F' ω α)) := fun α =>
    ⟨(hN _ (h_step_50765.box _ (aux_sym_1718 α) _ (h_step_49861 α))).1,
      (aux_lem_5172 (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.box _
        (aux_sym_34.mono ((aux_sym_460 S (hA α)).eqv.aux_sym_35 (h_step_15480 α)) (h_step_49173 α)) _
        ((aux_lem_5172 (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.smul θ _
          (aux_sym_34.mono (aux_sym_9660 (h_step_32455 α).1) (h_step_16582 α)))⟩
  have hV : ∀ α, AuxNs3846 (T • aux_sym_9505 W (fun ω => F ω α)) ∧ aux_sym_34 (fun ω => (F ω α, F' ω α)) (T • aux_sym_9505 W (fun ω => F ω α)) :=
    fun α => ⟨(aux_lem_13361 (h_step_34799 α).1).smul T,
      (aux_lem_5172 (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.smul T _ (aux_sym_34.mono (aux_sym_9660 (h_step_34799 α).1) (h_step_16463 α))⟩
  have hs : ∀ α, AuxNs3846 ((zmodPrimeNnrealDef_6 S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • aux_sym_9505 W (fun ω => F' ω α)) ⊞₂
      T • aux_sym_9505 W (fun ω => F ω α)) := fun α => by
    rw [hL α]
    exact (hN' _ (h_step_17456.box _ (h_step_17456.box _ (aux_sym_9701 α) _ (aux_sym_4469 α)) _ (h_step_17456.box _ (aux_sym_2765 α) _ (h_step_33109 α)))).1
  have aux_sym_7026 := finset_eq_of_nnreal_lem_10 h_step_23585 hx hV hs 1
  simp only [one_smul] at aux_sym_7026
  have h_step_28714 : (aux_decl_413 S n A (fun ω => F ω + F' ω) ⊞₂ θ • aux_sym_9505 W F') ⊞₂ T • aux_sym_9505 W F =
      aux_sym_4518 Finset.univ fun α => (zmodPrimeNnrealDef_6 S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • aux_sym_9505 W (fun ω => F' ω α)) ⊞₂
        T • aux_sym_9505 W (fun ω => F ω α) := by
    rw [← aux_sym_7026, h_step_39879, h_step_16394, aux_sym_670, aux_sym_670]
    congr 1
    exact (h_step_50765.aux_sym_8544 (u := fun α => zmodPrimeNnrealDef_6 S n (A α) (fun ω => F ω α + F' ω α))
      (v := fun α => θ • aux_sym_9505 W (fun ω => F' ω α)) (fun α _ => aux_sym_1718 α) (fun α _ => h_step_49861 α)).symm
  have h_step_32687 : (aux_decl_413 S n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • aux_sym_9505 W F) ⊞₂
        (aux_decl_413 S n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • aux_sym_9505 W F') =
      aux_sym_4518 Finset.univ fun α =>
        (zmodPrimeNnrealDef_6 S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ⊞₂ T • aux_sym_9505 W (fun ω => F ω α)) ⊞₂
          (zmodPrimeNnrealDef_6 S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ⊞₂ θ • aux_sym_9505 W (fun ω => F' ω α)) := by
    rw [h_step_39879, h_step_16394, aux_sym_670, aux_sym_670]
    simp only [aux_decl_413]
    rw [← h_step_17456.aux_sym_8544 (u := fun α => zmodPrimeNnrealDef_6 S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α))
        (v := fun α => T • aux_sym_9505 W (fun ω => F ω α)) (fun α _ => aux_sym_9701 α) (fun α _ => aux_sym_4469 α),
      ← h_step_17456.aux_sym_8544 (u := fun α => zmodPrimeNnrealDef_6 S n (fun i μ => A α i μ - θ) (fun ω => F' ω α))
        (v := fun α => θ • aux_sym_9505 W (fun ω => F' ω α)) (fun α _ => aux_sym_2765 α) (fun α _ => h_step_33109 α),
      ← h_step_17456.aux_sym_8544 (fun α _ => h_step_17456.box _ (aux_sym_9701 α) _ (aux_sym_4469 α)) (fun α _ => h_step_17456.box _ (aux_sym_2765 α) _ (h_step_33109 α))]
  rw [h_step_28714, h_step_32687]
  exact aux_eq_lem_11186 fun α _ => hL α

end aux_sym_9833.Cone
