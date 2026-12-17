module

public import Proofs.Measure.MeasureZmodPrime8
import Proofs.Measure.MeasureIntegralZmodEqZero
import Proofs.Measure.MeasureZmodPrimeEq14

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p}

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
theorem finset_eq_of_matrix_zmod_lem {n : ℕ} {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ n))) (hg : IsUnit g) : zmodFinsetDef_2 W n (fun α => aux_sym_378 (g α) E) = zmodFinsetDef_2 W n E ∧
      zmodFinsetDef_2 W n E = aux_sym_4518 (Finset.range n) fun i => aux_sym_9505 W fun ω α => aux_sym_27 p i (E α ω) :=
  ⟨(of_matrix_zmod_lem_5 E hg).aux_sym_3289 hE, finset_eq_lem_114 hE⟩
theorem lt_of_zmod_lem_11 {n : ℕ} {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) {B : aux_sym_788}
    (hB : B.Is fun ω α => E α ω) : ∃ h_step_14826, aux_sym_6440.aux_sym_9799 (zmodFinsetDef_2 W n E) h_step_14826 ∧ (AuxNs3846 (zmodFinsetDef_2 W n E) ∧ B.aux_sym_7508 (zmodFinsetDef_2 W n E)) ∧
      (AuxNs3846 h_step_14826 ∧ B.aux_sym_7508 h_step_14826) ∧ (∀ y, B.aux_sym_10349 W y → aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W n E) h_step_14826 y) ∧
      ∀ i < n, ∀ y, aux_sym_34 (fun ω α => aux_sym_1611 p i (E α ω)) y → aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W n E) h_step_14826 y :=
  aux_lt_lem_943 hE hB
theorem aux_sym_7565 {n : ℕ} {E : σ → aux_sym_1797 → ZMod (p ^ (n + 1))} (hE : AuxNs2909 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (γ : σ → ℕ → ℝ → ℝ≥0) (hγ : ∀ α i, aux_sym_5666 p (γ α i))
    (x : σ → W.M.F) (hx : ∀ α, aux_sym_34 (aux_sym_378 (g α) E) (x α))
    (h : ∀ α, aux_sym_7087 (aux_sym_6141 W (n + 1) (aux_sym_378 (g α) E)) (x α) (nnreal_aux_3 D (n + 1) (γ α) (aux_sym_378 (g α) E))) (hp : 3 ≤ p) :
    aux_sym_7087 (zmodFinsetDef_2 W (n + 1) E) (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ fun α =>
      aux_sym_4518 (Finset.range (n + 1)) fun i => D.aux_sym_2265 (γ α i) (aux_sym_623 i (g α) E)) := by
  have e : ∀ α, (aux_sym_4518 (Finset.range (n + 1)) fun i => D.aux_sym_2265 (γ α i) (aux_sym_623 i (g α) E)) =
      nnreal_aux_3 D (n + 1) (γ α) (zmodDef_46 (g α) E) :=
    fun α => aux_eq_lem_11186 fun i hi => by rw [eq_of_zmod_lem_117 _ _ (Finset.mem_range.1 hi)]
  simpa only [e] using finset_of_matrix_zmod_lem_2 hE hg hγ hx h hp
theorem iff_of_zmod_lem_17 {n : ℕ} {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : aux_sym_34 (fun ω β => E (i β) ω) x) (hy : aux_sym_34 (fun ω β => E (i β) ω) y) :
    aux_sym_7087 (zmodFinsetDef_2 W n E) x y ↔ aux_sym_7087 (zmodFinsetDef_2 W n (E ∘ i)) x y := by
  rw [aux_sym_7087, aux_sym_7087, eq_of_zmod_lem_366 hE i hx hy]
theorem integral_nnreal_le_of_zmod_lem (h : aux_sym_5591 p η l) {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : aux_sym_5666 p γ) {q y : aux_sym_6687 W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (aux_sym_8639 : ∀ L, AuxNs2909 L → aux_sym_7087 (aux_sym_6141 W (j + 1) L) (q L) (aux_sym_92 D η l j ϱ γ L))
    (ny : ∀ L, AuxNs2909 L → aux_sym_7087 (aux_sym_6141 W (j + 1) L) (y L) (aux_sym_92 D η l j ϱ 0 L)) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))}
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (C : Finset (OnePoint (ZMod p))) (s) :
    aux_sym_2804 (aux_sym_312 p C (aux_sym_5829 q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * aux_sym_197 η) + ∫ μ, (measure_integrable_eq_zero_of_finset_lem C).choose μ (γ μ) ∂measureEnnrealDef p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * aux_sym_197 η) + ∫ μ, (measure_integrable_eq_zero_of_finset_lem C).choose μ (γ μ) ∂measureEnnrealDef p ≤
        aux_sym_2804 (aux_sym_312 p C (aux_sym_5829 q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      aux_sym_7087 (zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) (aux_sym_312 p C (aux_sym_5829 q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • zmodDef_213 D η l j E₁ E₂ ⊞₂ zmodNnrealFinsetDef_14 D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, AuxNs3846 (aux_sym_312 p C (aux_sym_5829 q y E₁ E₂) s ⊞₂ t • zmodFinsetDef_2 W (j + 1) ![E₁, E₂])) :=
  integral_nnreal_le_of_zmod_lem_2 hE h hγ hq hy aux_sym_8639 ny C s
theorem aux_sym_8606.eq_of_zmod_nnreal_lem_72 (h : aux_sym_5591 p η l) {j : ℕ} {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G) {c ϱ : ℝ≥0} (h_step_2350 : c ≤ ϱ)
    {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) : aux_decl_243 W c (fun E => ϱ • G E) E = c • G E := by
  obtain ⟨E', h₂, ind⟩ := aux_lem_9289 (ZMod (p ^ j)) hE.1
  have h_step_42058 : AuxNs2909 (aux_sym_352 E E') := aux_sym_3104.2 ⟨hE, h₂, ind.symm⟩
  obtain ⟨hL, h_step_11791⟩ := ind.symm.aux_sym_4519 hE fun a => Equiv.addRight a
  change AuxNs2909 fun ω => E ω + E' ω at hL
  change Indep (fun ω => E ω + E' ω) E' at h_step_11791
  have eqv : Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.aux_sym_2841.eqv g E hE]
  have fix := fun L hL => hG.aux_sym_2841.eqv.aux_sym_35 (E := L) hL
  rw [eq_of_nnreal_lem_159 eqv c h_step_42058]
  obtain ⟨mem, sq, -, -, close⟩ := dist_le_lem_121 (aux_lem_5172 E).1 (aux_lem_5172 E).2 (ϱ • G E' ⊞₂ c • aux_sym_9505 W fun ω => E ω + E' ω)
  have upper : aux_sym_2804 (aux_decl_921 E (ϱ • G E' ⊞₂ c • aux_sym_9505 W fun ω => E ω + E' ω)) ^ 2 ≤
      aux_sym_2804 (c • G E) * aux_sym_2804 (aux_decl_921 E (ϱ • G E' ⊞₂ c • aux_sym_9505 W fun ω => E ω + E' ω)) := by
    refine sq.symm.trans_le ?_
    cases j with
    | succ n =>
      have := hG.aux_le_lem_10522 h_step_42058 h h_step_2350 mem
      rwa [aux_sym_7494 (c • _)] at this
    | zero =>
      have zero : ∀ L, AuxNs2909 L → G L = 0 := fun L hL => aux_iff_lem_479.1 (by simpa using hG.aux_sym_9005 h hL)
      have zero' : aux_sym_9505 W (fun ω => E ω + E' ω) = 0 := by rw [← aux_sym_10185 (D := D) hL]; exact aux_sym_8059 _
      rw [zero E' h₂, zero E hE, zero', aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_4274, aux_eq_zero_lem_1076, aux_eq_zero_lem_2150, zero_mul]
  have lower : aux_sym_2804 (c • G E) ^ 2 ≤ aux_sym_6129 (ϱ • G E' ⊞₂ c • aux_sym_9505 W fun ω => E ω + E' ω) (c • G E) := by
    have aux_sym_10119 : AuxStruct273 (AuxStruct245 D η l j) := of_nnreal_lem_153 fun _ => (aux_sym_5666.const 1).aux_sym_60 (aux_sym_9561 (p := p) η l).1
    have aux_sym_5426 := (aux_lem_5172 _).1.smul c _ (aux_sym_10119.eqv.aux_sym_35 hL)
    have flat : c • G (fun ω => E ω + E' ω) ⊞₂ ϱ • G E' = c • G E ⊞₂ ϱ • G E' := by
      rw [← add_tsub_cancel_of_le h_step_2350, ← eq_of_nnreal_lem_262, ← eq_of_nnreal_lem_262, ← aux_sym_7451, ← aux_sym_7451, hG.flat E E' h_step_42058]
    rw [← (hG.aux_sym_292 h hL).1, aux_sym_7451, (dist_eq_lem_62 h_step_11791.symm ((hG.aux_sym_2841.aux_sym_3123 _ h₂).smul ϱ)
      ((aux_lem_5172 _).1.smul ϱ _ (fix _ h₂)) ((aux_lem_5172 _).1.smul c _ (fix _ hL)) aux_sym_5426).2, aux_sym_7494 (ϱ • _), flat, aux_sym_876]
    have pos : ∀ u, AuxNs3134 u → 0 ≤ aux_sym_6129 (c • G E) u := fun u hu => by
      rw [aux_sym_1725]
      exact mul_nonneg c.2 (aux_le_lem_4315 hG.aux_sym_2841 hG.flat hE hu)
    have e₁ := aux_lem_27896 (c • G E) (c • G E ⊞₂ ϱ • G E') (c • AuxStruct245 D η l j fun ω => E ω + E' ω)
    have e₂ := aux_lem_27896 (c • G E) (c • G E) (ϱ • G E')
    rw [aux_sym_2604] at e₂
    linarith [pos _ (aux_sym_5426.aux_lem_32935 hL.1), pos _ (((aux_lem_5172 _).1.smul ϱ _ (fix _ h₂)).aux_lem_32935 h₂.1)]
  have := close _ ((aux_lem_5172 E).1.smul c _ (fix E hE))
  rw [aux_decl_921] at upper ⊢
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (aux_sym_2804 (c • G E) - aux_sym_2804 (proj {y | aux_sym_34 E y} (ϱ • G E' ⊞₂ c • aux_sym_9505 W fun ω => E ω + E' ω)))]
theorem aux_sym_8606.eq_of_zmod_nnreal_lem_9 (h : aux_sym_5591 p η l) {j : ℕ} {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G) {c ϱ : ℝ≥0} (h_step_2350 : c ≤ ϱ)
    {E : aux_sym_1797 → ZMod (p ^ (j + 1))} {E' : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 (aux_sym_352 E E')) :
    aux_decl_921 E (c • aux_sym_9505 W (fun ω => E ω + up p j (E' ω)) ⊞₂ ϱ • G E') = c • auxDef_6216 G E := by
  obtain ⟨h₁, h₂, h₁₂⟩ := aux_sym_3104.1 hE
  have split : AuxNs2909 (aux_sym_352 (aux_sym_1611 p 0 ∘ E) (aux_sym_5456 p j ∘ E)) :=
    h₁.comp (aux_lem_18682 (Equiv.ofBijective _ (zmod_bijective_lem_7 j)))
  obtain ⟨u₀, u₁, ind⟩ := aux_sym_3104.1 split
  have back : auxDef_10189 E (aux_sym_352 (aux_sym_1611 p 0 ∘ E) (aux_sym_5456 p j ∘ E)) := fun _ _ e => (zmod_bijective_lem_7 j).1 e
  have aux_sym_10442 : auxDef_10189 (aux_sym_352 (aux_sym_1611 p 0 ∘ E) (aux_sym_5456 p j ∘ E)) E := fun _ _ e => by simp [e]
  have h_step_19804 : Indep (aux_sym_1611 p 0 ∘ E) (aux_sym_352 E' (aux_sym_5456 p j ∘ E)) :=
    ((h₁₂.symm.mono (fun _ _ e => e) aux_sym_10442).aux_lem_58 ind).2
  have h_step_25984 : Indep (aux_sym_5456 p j ∘ E) E' := h₁₂.mono (fun _ _ => congrArg _) fun _ _ e => e
  have hL := (h_step_25984.aux_sym_4519 u₁ fun a => Equiv.addRight a).1
  change AuxNs2909 fun ω => (aux_sym_5456 p j ∘ E) ω + E' ω at hL
  have low : auxDef_10189 (fun ω => (aux_sym_5456 p j ∘ E) ω + E' ω) (aux_sym_352 E' (aux_sym_5456 p j ∘ E)) := fun _ _ e =>
    congrArg (fun a => a.2 + a.1) e
  have aux_sym_8653 : aux_sym_9505 W (fun ω => E ω + up p j (E' ω)) = aux_sym_9505 W (aux_sym_1611 p 0 ∘ E) ⊞₂ aux_sym_9505 W fun ω => (aux_sym_5456 p j ∘ E) ω + E' ω := by
    rw [← (aux_sym_9780 (h_step_19804.mono (fun _ _ e => e) low)).1]
    refine aux_eq_lem_12077 (fun ω ω' e => (zmod_bijective_lem_7 j).1 ?_) fun ω ω' e => ?_
    · simp only [aux_sym_2557]
      exact e
    · have := congrArg (fun a => (aux_sym_1611 p 0 a, aux_sym_5456 p j a)) e
      simp only [aux_sym_2557] at this
      exact this
  have n₀ := (aux_lem_13361 (W := W) u₀.1).smul c
  have f₀ := (aux_lem_5172 _).1.smul c _ (aux_sym_9660 (W := W) u₀.1)
  have fL := (aux_lem_5172 _).1.smul c _ ((aux_sym_9660 (W := W) hL.1).mono low)
  have aux_sym_6904 := (aux_lem_5172 (aux_sym_352 E' (aux_sym_5456 p j ∘ E))).1.smul ϱ _ ((hG.aux_sym_2841.eqv.aux_sym_35 h₂).mono fun _ _ => congrArg Prod.fst)
  have eqv : Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.aux_sym_2841.eqv g E hE]
  rw [aux_sym_8653, aux_sym_7451, ← (dist_eq_lem_62 h_step_19804 n₀ f₀ fL aux_sym_6904).2, aux_eq_lem_9214 back aux_sym_10442,
    aux_eq_lem_11515 h_step_19804 (fun _ _ => congrArg Prod.snd) n₀ f₀ ((aux_lem_5172 _).1.box _ fL _ aux_sym_6904), aux_sym_7494 _ (ϱ • _),
    ← eq_of_nnreal_lem_159 eqv c (aux_sym_3104.2 ⟨u₁, h₂, h_step_25984⟩), hG.eq_of_zmod_nnreal_lem_72 h h_step_2350 u₁, auxDef_6216, aux_sym_7451]

end aux_sym_4249.aux_sym_1256
