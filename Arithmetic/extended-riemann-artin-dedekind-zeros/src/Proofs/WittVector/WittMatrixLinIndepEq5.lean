module

public import Proofs.Matrix.MatrixZmodPrime40
public import Proofs.Measure.MeasureMatrixZmodEq8
public import Proofs.Measure.MeasurableMeasureIntegrable86
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureAlgHomSubgroup2
public import Proofs.Measure.MeasureFilterDist26
public import Proofs.Measure.MeasureFilterEnnrealEq11
public import Proofs.Measure.MeasurableMeasureAlgHomDefs2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_10207.AuxNs2450 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs1186

section Lattice
variable {L : Type} [aux_sym_7861 L]

theorem eq_of_nnreal_lem_411 (e : AuxNs723 L) (t : ℝ≥0) (x : aux_sym_6440 L) : e • (t • x) = t • (e • x) :=
  aux_sym_6440.eq_of_nnreal_lem_495 _ _ _ t x

theorem aux_eq_zero_lem_1361 (e : AuxNs723 L) : e • (0 : aux_sym_6440 L) = 0 :=
  aux_sym_6440.aux_eq_zero_lem_473 _ _ _

theorem eq_of_finset_lem_363 (e : AuxNs723 L) {σ : Type} (s : Finset σ) (x : σ → aux_sym_6440 L) :
    e • aux_sym_1256.aux_sym_4518 s x = aux_sym_1256.aux_sym_4518 s fun α => e • x α := by
  simp only [aux_sym_1256.aux_sym_4518]
  induction s.toList with
  | nil => exact aux_eq_zero_lem_1361 e
  | cons b l ih => simp only [List.map_cons, List.foldr_cons]; rw [AuxNs723.aux_sym_7451, ih]

theorem of_nnreal_lem_33 {x y : aux_sym_6440 L} {c : ℝ} (h : aux_sym_7087 x y c) (t : ℝ≥0) : aux_sym_7087 (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [aux_sym_6440.aux_eq_lem_22, aux_sym_6440.aux_eq_lem_22, aux_sym_6440.aux_eq_lem_4879, aux_sym_6440.aux_eq_lem_4879, NNReal.coe_zero, zero_mul]
    exact aux_sym_7087.aux_sym_169 _ le_rfl
  · have key : ∀ a : ℝ, (a - t * c) / t = a / t - c := fun a => by
      have : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht
      field_simp
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rw [aux_sym_6440.aux_sym_10291 ht, aux_sym_6440.aux_sym_10291 ht, key]
      exact h.1 _
    · rw [aux_sym_6440.aux_sym_10291 ht, aux_sym_6440.aux_sym_10291 ht, key]
      exact h.2 _

theorem aux_lem_32133 {σ : Type} (s : Finset σ) {x y : σ → aux_sym_6440 L} {c : ℝ} (h : ∀ α, aux_sym_7087 (x α) (y α) c) :
    aux_sym_7087 (aux_sym_1256.aux_sym_4518 s x) (aux_sym_1256.aux_sym_4518 s y) (s.card * c) := by
  have lists : ∀ l : List σ, aux_sym_7087 ((l.map x).foldr (· ⊞₂ ·) 0) ((l.map y).foldr (· ⊞₂ ·) 0) (l.length * c) := by
    intro l
    induction l with
    | nil => simpa using aux_sym_7087.aux_sym_169 (0 : aux_sym_6440 L) le_rfl
    | cons b l ih =>
      simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
      exact ((h b).box ih).mono (le_of_eq (by ring))
  simpa [aux_sym_1256.aux_sym_4518, Finset.length_toList] using lists s.toList
end Lattice

section AuxNs5963
variable {p : ℕ} [Fact p.Prime] {A : Type} [Fintype A]

theorem sum_eq_lem_167 (r : A → AuxNs265 p) (n : ℕ) : finsuppSumDef_2 r n = ∑ k, if aux_sym_6703 A k = n then r k else 0 := by
  unfold finsuppSumDef_2
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]

theorem aux_lem_24868 (r : A → AuxNs265 p) (k : A) : finsuppSumDef_2 r (aux_sym_6703 A k) = r k := by
  rw [sum_eq_lem_167, Finset.sum_eq_single k (fun k' _ hk' => by simp [(aux_sym_6703 A).injective.ne hk'])
    (fun hk => absurd (Finset.mem_univ k) hk)]
  simp

theorem aux_eq_zero_lem_1978 (r : A → AuxNs265 p) {n : ℕ} (hn : ∀ k, aux_sym_6703 A k ≠ n) : finsuppSumDef_2 r n = 0 := by
  rw [sum_eq_lem_167]
  simp [hn]

theorem aux_ne_zero_lem_238 (k : A) : aux_sym_6703 A k ≠ 0 := by
  simp [aux_sym_6703]

theorem witt_eq_of_matrix_lem_2 [DecidableEq A] {σ : Type} (l : A) (t : (aux_sym_7932 p)ˣ) (w : Matrix σ A (AuxNs265 p)) (α : σ) :
    finsuppSumDef_2 (aux_sym_4969 l t w α) = (finsuppSumDef_2 (w α)).update (aux_sym_6703 A l)
      (WittVector.teichmuller p (t : aux_sym_7932 p) * finsuppSumDef_2 (w α) (aux_sym_6703 A l)) := by
  ext n
  rw [Finsupp.update_apply]
  by_cases hn : ∃ k, aux_sym_6703 A k = n
  · obtain ⟨k, rfl⟩ := hn
    simp only [aux_lem_24868, (aux_sym_6703 A).injective.eq_iff]
    by_cases hk : k = l
    · subst hk
      simp [aux_sym_4969]
    · simp [aux_sym_4969, hk]
  · push Not at hn
    rw [aux_eq_zero_lem_1978 _ hn, aux_eq_zero_lem_1978 _ hn, ite_eq_right_iff.2 fun e => absurd e.symm (hn l)]

theorem of_matrix_lem_239 {σ : Type} {w : Matrix σ A (AuxNs265 p)} (hw : AuxNs564 w) (α : σ) :
    (finsuppSumDef_2 (w α)).auxDef_149 := by
  have ne : (fun l => (w α l).coeff 0) ≠ 0 := LinearIndependent.ne_zero α hw
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  exact ⟨aux_sym_6703 A l, by rw [aux_lem_24868]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

omit [Fintype A] in
theorem of_matrix_lem_232 [NeZero p] {σ : Type} [DecidableEq A] (l : A) (t : (aux_sym_7932 p)ˣ) {w : Matrix σ A (AuxNs265 p)}
    (hw : AuxNs564 w) : AuxNs564 (aux_sym_4969 l t w) := by
  let f : (A → aux_sym_7932 p) →ₗ[aux_sym_7932 p] (A → aux_sym_7932 p) :=
    { toFun := fun v k => if k = l then (t : aux_sym_7932 p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have aux_sym_6527 := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using aux_sym_6527
    · simpa [f, hk] using aux_sym_6527
  have aux_sym_6674 : (fun α k => (aux_sym_4969 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, aux_sym_4969, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, aux_sym_4969, hk]
  unfold AuxNs564
  rw [aux_sym_6674]
  exact hw.map' f ker
end AuxNs5963

end AuxNs1186

open AuxNs1186 in
theorem aux_lem_31688 : AuxNs1186 := by
  intro h_step_19636 move p _ _ W _ D S U lam m hU hI ok R A _ _ Z h g l aux_sym_5944 hg0 hgh h_step_35543 σ _ w a t hw
  set H := aux_decl_333 m Z with h_step_41540
  have hH := h_step_19636 p m Z aux_sym_5944
  let B : Matrix σ A (AuxNs265 p) → R.Ω.F := fun u => aux_sym_1256.aux_sym_4518 Finset.univ fun α =>
    aux_sym_1256.aux_sym_4518 Finset.univ fun j : Fin (m + 1) => a (α, j) • R.Λ.line (finsuppSumDef_2 (u α)) ((j : ℕ) + 1)
  have hj : ∀ j : Fin (m + 1), (j : ℕ) + 1 ≤ m + 1 := fun j => by omega
  have aux_sym_10642 : ∀ r : A → AuxNs265 p, finsuppSumDef_2 r 0 = 0 := fun r => aux_eq_zero_lem_1978 r fun k => aux_ne_zero_lem_238 k
  have term : ∀ u : Matrix σ A (AuxNs265 p), AuxNs564 u → ∀ α (j : Fin (m + 1)),
      H • aux_sym_2222 R.hφ (R.Λ.line (finsuppSumDef_2 (u α)) ((j : ℕ) + 1)) =
        h • aux_sym_2222 R.hφ (R.X.a g • R.Λ.line (finsuppSumDef_2 (u α)) ((j : ℕ) + 1)) := by
    intro u hu α j
    rw [R.Λ.fld_2058 g _ _ (aux_sym_10642 _) (of_matrix_lem_239 hu α) (hj j) hg0 hgh]
    refine move p W D S U lam m hU hI ok R h H g _ _ (aux_sym_10642 _) (of_matrix_lem_239 hu α) (hj j) hg0 hgh ?_
    intro n hn
    by_cases hk : ∃ k, aux_sym_6703 A k = n
    · obtain ⟨k, rfl⟩ := hk
      rw [hH k, h_step_35543 k]
    · push Not at hk
      exact absurd (aux_eq_zero_lem_1978 _ hk) hn
  have expand : ∀ u : Matrix σ A (AuxNs265 p), AuxNs564 u →
      nnrealFinsetDef_5 R Z u a = aux_sym_2222 (R.hφ.comp (W.fld_1840 h)) (R.X.a g • B u) := by
    intro u hu
    show H • _ = h • aux_sym_2222 R.hφ (R.X.a g • B u)
    simp only [B, eq_of_finset_lem_363, eq_of_nnreal_lem_411]
    show aux_sym_2222 (W.fld_1840 H) _ = aux_sym_2222 (W.fld_1840 h) (aux_sym_2222 R.hφ _)
    simp only [aux_sym_1256.eq_of_finset_lem_145, aux_sym_3844.aux_sym_10195]
    refine congrArg _ (funext fun α => congrArg _ (funext fun j => congrArg _ ?_))
    exact term u hu α j
  have pull : ∀ (aux_sym_9049 : ℕ) (s : (aux_sym_7932 p)ˣ) (Y : R.Ω.F),
      auxDef_4375 ((auxDef_1091 R h g (aux_sym_6703 A l)).tor p aux_sym_9049 s) • aux_sym_2222 (R.hφ.comp (W.fld_1840 h)) (R.X.a g • Y) =
        aux_sym_2222 (R.hφ.comp (W.fld_1840 h)) (R.X.a g • (auxDef_4375 ((R.X.aux_sym_1545 (aux_sym_6703 A l)).tor p aux_sym_9049 s) • Y)) := by
    intro aux_sym_9049 s Y
    have aux_sym_5190 : auxDef_1091 R h g (aux_sym_6703 A l) =
        AuxNs5727.map (R.hφ.comp (W.fld_1840 h)) (R.X.auxDef_9838 g (R.X.aux_sym_1545 (aux_sym_6703 A l))) := rfl
    rw [aux_sym_5190, ← AuxNs5727.aux_eq_lem_6581 _ (R.hφ.comp (W.fld_1840 h)), ← aux_eq_lem_3124, smul_smul, ← R.X.aux_eq_lem_7418, mul_smul]
  have line : ∀ i : σ × Fin (m + 1), eventuallyFilterDef_6 p
      (fun aux_sym_9049 => auxDef_4375 ((R.X.aux_sym_1545 (aux_sym_6703 A l)).tor p aux_sym_9049 (auxDef_10369 aux_sym_9049 t)) •
        R.Λ.line (finsuppSumDef_2 (w i.1)) ((i.2 : ℕ) + 1))
      (R.Λ.line (finsuppSumDef_2 (aux_sym_4969 l t w i.1)) ((i.2 : ℕ) + 1)) := by
    intro i
    rw [witt_eq_of_matrix_lem_2]
    exact R.Λ.fld_733 _ t _ _ (aux_ne_zero_lem_238 l) (aux_sym_10642 _) (of_matrix_lem_239 hw i.1) (hj i.2)
  choose c hc using line
  set C : ℝ := ∑ i, |c i| with hC
  set aux_sym_998 : ℝ := ∑ i, (a i : ℝ) with h_step_5902
  have aux_sym_9176 : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hci : ∀ i, c i ≤ C := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  have hai : ∀ i, (a i : ℝ) ≤ aux_sym_998 := fun i =>
    Finset.single_le_sum (f := fun i => (a i : ℝ)) (fun i _ => (a i).2) (Finset.mem_univ i)
  refine ⟨(Finset.univ : Finset σ).card * ((Finset.univ : Finset (Fin (m + 1))).card * (aux_sym_998 * C)), ?_⟩
  filter_upwards [eventually_all.2 hc] with aux_sym_9049 hD
  have h_step_5827 : (0 : ℝ) < (p : ℝ) ^ aux_sym_9049 := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have hCD : 0 ≤ C / (p : ℝ) ^ aux_sym_9049 := div_nonneg aux_sym_9176 h_step_5827.le
  rw [expand w hw, expand _ (of_matrix_lem_232 l t hw), pull]
  refine (aux_iff_lem_240 _).2 (aux_sym_7087.smul _ ?_)
  simp only [B, eq_of_finset_lem_363, eq_of_nnreal_lem_411]
  have inner : ∀ α, aux_sym_7087
      (aux_sym_1256.aux_sym_4518 Finset.univ fun j : Fin (m + 1) => a (α, j) •
        (auxDef_4375 ((R.X.aux_sym_1545 (aux_sym_6703 A l)).tor p aux_sym_9049 (auxDef_10369 aux_sym_9049 t)) • R.Λ.line (finsuppSumDef_2 (w α)) ((j : ℕ) + 1)))
      (aux_sym_1256.aux_sym_4518 Finset.univ fun j : Fin (m + 1) => a (α, j) •
        R.Λ.line (finsuppSumDef_2 (aux_sym_4969 l t w α)) ((j : ℕ) + 1))
      ((Finset.univ : Finset (Fin (m + 1))).card * (aux_sym_998 * (C / (p : ℝ) ^ aux_sym_9049))) := by
    intro α
    refine aux_lem_32133 _ fun j => ?_
    refine (of_nnreal_lem_33 ((hD (α, j)).mono (div_le_div_of_nonneg_right (hci _) h_step_5827.le)) _).mono ?_
    exact mul_le_mul_of_nonneg_right (hai _) hCD
  refine (aux_lem_32133 _ inner).mono (le_of_eq ?_)
  ring

end aux_sym_10207.AuxNs2450.AuxNs4129
