module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasureMatrixZmodEq17
import Proofs.Measure.MeasureDistSqrt2
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Metric.DistNnrealFinset19
import Proofs.Metric.DistNnrealFinset16
import Proofs.ZMod.ZmodFinsetCard20
import Proofs.Measure.MeasureDistLogLe13
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasurableMeasureEnnreal3
import Proofs.Measure.MeasureFilterDistExists3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.FilterLogNs2

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.Filter aux_sym_10207.AuxNs77 aux_sym_10207.AuxNs829

open Classical

variable {w : aux_sym_9833.AuxNs1686}

def finsetDef_184 {G : Type} {κ r : ℕ} (𝓔 : Finset (AuxStruct196 κ r → ℤ)) (N : ℕ) (γ : G → aux_sym_8954 𝓔 N) : auxDef_993 G κ r → ℤ :=
  fun α => finsetDef_400 𝓔 N (γ α.1.1) (α.1.2, α.2)

theorem card_le_of_finset_lem_6 {κ r : ℕ} (𝓔 : Finset (AuxStruct196 κ r → ℤ)) (N : ℕ) [NeZero N] (b : ℕ)
    (hinj : Function.Injective (finsetDef_400 𝓔 N)) (hb : ∀ x α, |finsetDef_400 𝓔 N x α| ≤ (b : ℤ)) :
    Fintype.card (aux_sym_8954 𝓔 N) ≤ (2 * b + 1) ^ Fintype.card (AuxStruct196 κ r) := by
  have hsub : Finset.univ.image (finsetDef_400 𝓔 N) ⊆
      Fintype.piFinset fun _ : AuxStruct196 κ r => Finset.Icc (-(b : ℤ)) b := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact Fintype.mem_piFinset.2 fun α => Finset.mem_Icc.2 (abs_le.1 (hb x α))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Fintype.card_piFinset, Finset.card_univ] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Int.card_Icc]
  congr 1
  omega

theorem aux_lem_7158 {Γ Δ : Type} {X : aux_sym_1797 → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (f ∘ X) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun x y h => by simp only [Function.comp_apply, hI h]⟩

theorem aux_lem_18272 {Γ Δ : Type} {X : aux_sym_1797 → Γ} (hX : Loc X) (f : Γ → Δ) :
    aux_sym_34 X (aux_sym_9505 w.A.toAuxStruct53 (f ∘ X)) := by
  intro g hg
  refine aux_sym_9660 (aux_lem_7158 hX f) g ?_
  change f ∘ X ∘ g.1.symm = f ∘ X
  exact congrArg (f ∘ ·) hg

theorem aux_mem_lem_2778 {Γ Δ : Type} [Fintype Γ] {X : aux_sym_1797 → Γ} (hX : Loc X) (f : Γ → Δ) :
    aux_sym_9505 w.A.toAuxStruct53 (f ∘ X) ∈ auxDef_11741 w.A X := by
  refine ⟨aux_lem_18272 hX f, ?_⟩
  have e : aux_sym_9505 w.A.toAuxStruct53 (f ∘ X) = aux_sym_9505 w.A.toAuxStruct53 (Set.rangeFactorization f ∘ X) :=
    aux_eq_lem_12077 (fun _ _ h => congrArg Subtype.val h) (fun _ _ h => Subtype.ext h)
  rw [e]
  exact aux_eq_zero_lem_1193 _ (aux_lem_7158 hX _)

theorem mem_of_list_lem_46 {Γ ι : Type} (Z : aux_sym_1797 → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ auxDef_11741 w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ auxDef_11741 w.A Z := by
  induction l with
  | nil => exact (aux_lem_16178 w.A Z).zero
  | cons i l ih => exact (aux_lem_16178 w.A Z).box _ (hu i) _ ih

theorem finset_of_list_lem_2 {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, aux_sym_1797 → Γ k} (aux_sym_5944 : AuxNs2970 Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ auxDef_11741 w.A (Z k)) :
    aux_sym_4518 Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => aux_sym_4518 Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, aux_sym_10020.aux_sym_4274]
  | cons i l ih =>
    show aux_sym_4518 Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      aux_sym_4518 Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => aux_sym_4518 Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((dist_finset_eq_lem_6 w.A aux_sym_5944 (fun k => hu k i)
      fun k => mem_of_list_lem_46 (Z k) l (u k) fun j => hu k j).2).symm

theorem of_nnreal_finset_lem_10 {G : Type} [Fintype G] [DecidableEq G] {κ r : ℕ} (𝓔 : Finset (AuxStruct196 κ r → ℤ)) (N : ℕ)
    [NeZero N] (hinj : Function.Injective (finsetDef_400 𝓔 N)) (v : AuxNs269) (ρ : ℝ≥0) :
    aux_sym_7087 (aux_sym_86.nnrealDef_133 (w := w) r v ρ (finsetDef_184 (G := G) 𝓔 N))
      (AuxStruct302.aux_decl_151 fun _ : G => AuxNs207.nnreal_aux ρ id (auxDef_66 (w := w) r v (finsetDef_400 𝓔 N))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨h_step_22154, hI⟩ := (aux_iff_lem_1763 (E := fun g o => X o g)).1 hX
  have hL : ∀ g, Loc (fun o => X o g) := fun g => (h_step_22154 g).1
  have aux_sym_10077 : ∀ i, aux_sym_9505 w.A.toAuxStruct53 (fun o => auxDef_10052 v i (finsetDef_184 (G := G) 𝓔 N (X o))) =
      aux_sym_4518 Finset.univ fun g => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (finsetDef_400 𝓔 N (X o g)) := by
    intro i
    refine Eq.trans ?_
      (finset_eq_lem_162 w.A (aux_lem_30452 hI fun _ x => auxDef_10052 v i (finsetDef_400 𝓔 N x)) fun g => aux_lem_7158 (hL g) _).symm
    refine aux_eq_lem_12077 ?_ ?_
    · intro o o' e
      funext p
      exact congrFun (congrFun e p.1.1) (p.1.2, p.2)
    · intro o o' e
      funext g p
      exact congrFun e ((g, p.1), p.2)
  have h_step_10874 : aux_sym_9505 w.A.toAuxStruct53 (fun o => finsetDef_184 (G := G) 𝓔 N (X o)) =
      aux_sym_4518 Finset.univ fun g => aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o g) := by
    have e : aux_sym_9505 w.A.toAuxStruct53 (fun o => finsetDef_184 (G := G) 𝓔 N (X o)) = aux_sym_9505 w.A.toAuxStruct53 X := by
      refine aux_eq_lem_12077 ?_ ?_
      · intro o o' e
        exact congrArg (finsetDef_184 (G := G) 𝓔 N) e
      · intro o o' e
        funext g
        apply hinj
        funext p
        exact congrFun e ((g, p.1), p.2)
    rw [e]
    exact (finset_eq_lem_162 w.A hI hL).symm
  have hmem : ∀ g i, (aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (finsetDef_400 𝓔 N (X o g))) ∈
      auxDef_11741 w.A (fun o => X o g) := fun g i => aux_mem_lem_2778 (hL g) (fun x => auxDef_10052 v i (finsetDef_400 𝓔 N x))
  have hA : ∀ g, (aux_sym_4518 (Finset.range r) fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (finsetDef_400 𝓔 N (X o g))) ∈
      auxDef_11741 w.A (fun o => X o g) := fun g => mem_of_list_lem_46 _ _ _ fun i => hmem g i
  have hB : ∀ g, (ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o g)) ∈ auxDef_11741 w.A (fun o => X o g) :=
    fun g => (aux_lem_16178 w.A _).smul ρ _ (aux_mem_lem_2778 (hL g) id)
  have e1 : (aux_sym_4518 (Finset.range r) fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (finsetDef_184 (G := G) 𝓔 N (X o))) =
      aux_sym_4518 Finset.univ fun g => aux_sym_4518 (Finset.range r) fun i =>
        aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (finsetDef_400 𝓔 N (X o g)) := by
    rw [show (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (finsetDef_184 (G := G) 𝓔 N (X o))) =
      fun i => aux_sym_4518 Finset.univ fun g => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (finsetDef_400 𝓔 N (X o g)) from funext aux_sym_10077]
    exact (finset_of_list_lem_2 hI (Finset.range r).toList
      (fun g i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (finsetDef_400 𝓔 N (X o g))) hmem).symm
  have e2 : ρ • aux_sym_9505 w.A.toAuxStruct53 (fun o => finsetDef_184 (G := G) 𝓔 N (X o)) =
      aux_sym_4518 Finset.univ fun g => ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o g) := by
    rw [h_step_10874, aux_sym_9833.aux_sym_670]
  show (aux_sym_4518 (Finset.range r) fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (finsetDef_184 (G := G) 𝓔 N (X o))) ⊞₂
      ρ • aux_sym_9505 w.A.toAuxStruct53 (fun o => finsetDef_184 (G := G) 𝓔 N (X o)) =
    aux_sym_4518 Finset.univ fun g => (aux_sym_4518 (Finset.range r) fun i =>
      aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (finsetDef_400 𝓔 N (X o g))) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o g)
  rw [e1, e2]
  exact (dist_finset_eq_lem_6 w.A hI hA hB).2

theorem nnreal_of_log_finset_lem {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (v : AuxNs269) {G : Type} [Fintype G] [DecidableEq G]
    {κ r : ℕ} (𝓔 : Finset (AuxStruct196 κ r → ℤ)) (N : ℕ) [NeZero N] (B Θ : ℝ) (hinj : Function.Injective (finsetDef_400 𝓔 N))
    (hB : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ B) {q q' : ℕ} [NeZero q] [NeZero q'] (hq' : B * sc.T ^ 4 ≤ q')
    (h_step_22689 : (q' : ℝ) ≤ q) (h_step_7959 : Real.log q ≤ Θ) (hΘ : 100 ≤ Θ) (ρ₀ : ℕ) (hρ : (ρ₀ : ℝ) ≤ Θ) (hr : (r : ℝ) + ρ₀ ≤ sc.T)
    (hM : (Fintype.card (auxDef_993 G κ r) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (Y : AuxStruct302 w (Box fun _ : auxDef_993 G κ r => q)) :
    Le (zmodFinsetDef_19 (G := G) 𝓔 N) (aux_sym_86.aux_sym_201 (fun _ : auxDef_993 G κ r => q') v (ρ₀ : ℝ≥0) Y)
      (AuxStruct302.aux_decl_151 fun _ : G => AuxNs207.nnreal_aux (ρ₀ : ℝ≥0) id (auxDef_66 (w := w) r v (finsetDef_400 𝓔 N))) (aux_sym_7357.aux_decl_302 sc 5) := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) aux_sym_9897.1
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := by linarith
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have h_step_39069 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q')
  have h_step_26114 : (Fintype.card (auxDef_993 G κ r) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hM.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  have h_step_16102 : ∀ (γ : G → aux_sym_8954 𝓔 N) (α : auxDef_993 G κ r), (|finsetDef_184 𝓔 N γ α| : ℝ) * sc.T ^ 4 ≤ q' := by
    intro γ α
    have h1 : |((finsetDef_184 𝓔 N γ α : ℤ) : ℝ)| ≤ B := hB _ _
    calc (|finsetDef_184 𝓔 N γ α| : ℝ) * sc.T ^ 4 ≤ B * sc.T ^ 4 :=
          mul_le_mul_of_nonneg_right (by simpa only [Int.cast_abs] using h1) (by positivity)
      _ ≤ q' := hq'
  have h_step_30448 : Real.log q' ≤ Θ := (Real.log_le_log (by linarith) h_step_22689).trans h_step_7959
  have h_step_55426 : Real.log (∏ _α : auxDef_993 G κ r, (q : ℝ)) + Real.log (∏ _α : auxDef_993 G κ r, (q' : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    simp only [Finset.prod_const, Finset.card_univ, Real.log_pow]
    have h1 := mul_le_mul_of_nonneg_left h_step_7959 (Nat.cast_nonneg (Fintype.card (auxDef_993 G κ r)) : (0 : ℝ) ≤ _)
    have h2 := mul_le_mul_of_nonneg_left h_step_30448 (Nat.cast_nonneg (Fintype.card (auxDef_993 G κ r)) : (0 : ℝ) ≤ _)
    nlinarith
  obtain ⟨b, hb, hbq⟩ : ∃ b : ℕ, (∀ x α, |finsetDef_400 𝓔 N x α| ≤ (b : ℤ)) ∧ (b : ℝ) ≤ q := by
    refine ⟨⌊B⌋.toNat, fun x α => ?_, ?_⟩
    · have h1 : |((finsetDef_400 𝓔 N x α : ℤ) : ℝ)| ≤ B := hB x α
      have h2 : |finsetDef_400 𝓔 N x α| ≤ ⌊B⌋ := Int.le_floor.2 (by rw [Int.cast_abs]; exact h1)
      exact h2.trans (Int.self_le_toNat _)
    · have h3 : (((⌊B⌋.toNat : ℕ) : ℤ) : ℝ) ≤ max B 0 := by
        rw [Int.toNat_eq_max]
        push_cast
        exact max_le_max (Int.floor_le B) le_rfl
      rw [Int.cast_natCast] at h3
      refine h3.trans (max_le ?_ (by linarith))
      by_cases hB0 : B ≤ 0
      · linarith
      · have h4 : B ≤ B * sc.T ^ 4 := le_mul_of_one_le_right (le_of_lt (not_le.1 hB0)) (one_le_pow₀ aux_sym_9572)
        linarith
  have hcard := card_le_of_finset_lem_6 𝓔 N b hinj hb
  have h_step_52122 : (Fintype.card (auxDef_993 G κ r) : ℝ) = (Fintype.card (AuxStruct196 κ r) * Fintype.card G : ℕ) := by
    simp only [auxDef_993, AuxStruct196, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_step_17757 : Real.log (3 * q) ≤ 2 * Θ := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hΓ : Real.log (Fintype.card (G → aux_sym_8954 𝓔 N)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    rw [Fintype.card_fun]
    have aux_sym_5406 : ((Fintype.card (aux_sym_8954 𝓔 N) ^ Fintype.card G : ℕ) : ℝ) ≤
        (3 * q : ℝ) ^ (Fintype.card (AuxStruct196 κ r) * Fintype.card G) := by
      rw [pow_mul]
      push_cast
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      calc (Fintype.card (aux_sym_8954 𝓔 N) : ℝ) ≤ ((2 * b + 1 : ℕ) : ℝ) ^ Fintype.card (AuxStruct196 κ r) := by exact_mod_cast hcard
        _ ≤ (3 * q) ^ Fintype.card (AuxStruct196 κ r) := pow_le_pow_left₀ (by positivity) (by push_cast;     linarith) _
    rcases Nat.eq_zero_or_pos (Fintype.card (aux_sym_8954 𝓔 N) ^ Fintype.card G) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.rpow_nonneg aux_sym_4786 _
    · calc Real.log ((Fintype.card (aux_sym_8954 𝓔 N) ^ Fintype.card G : ℕ) : ℝ)
            ≤ Real.log ((3 * q : ℝ) ^ (Fintype.card (AuxStruct196 κ r) * Fintype.card G)) :=
            Real.log_le_log (by exact_mod_cast hpos) aux_sym_5406
        _ = ((Fintype.card (AuxStruct196 κ r) * Fintype.card G : ℕ) : ℝ) * Real.log (3 * q) := Real.log_pow _ _
        _ ≤ (Fintype.card (auxDef_993 G κ r) : ℝ) * (2 * Θ) := by
            rw [h_step_52122]
            exact mul_le_mul_of_nonneg_left h_step_17757 (Nat.cast_nonneg _)
        _ ≤ _ := h_step_26114
  have hnm : (Fintype.card (auxDef_993 G κ r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) hM
  have h_step_36575 := aux_sym_86.of_zmod_log_lem_7 (Φ := G × Fin κ) (r := r) (q := fun _ => q) (q' := fun _ => q')
    (Γ := G → aux_sym_8954 𝓔 N) aux_sym_9897 v (ρ₀ : ℝ≥0) (by exact_mod_cast hr) Y (finsetDef_184 𝓔 N) h_step_16102 h_step_55426 hΓ hnm
  have h2 := aux_lem_32163 h_step_36575 (of_nnreal_finset_lem_10 (w := w) (G := G) 𝓔 N hinj v (ρ₀ : ℝ≥0))
  rw [mul_zero, add_zero] at h2
  exact h2

end aux_sym_10207.AuxNs77.FilterLogNs2
