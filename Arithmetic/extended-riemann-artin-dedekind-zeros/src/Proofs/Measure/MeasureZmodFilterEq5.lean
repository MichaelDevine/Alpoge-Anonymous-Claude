module

public import Proofs.Measure.MeasureZmodFilter12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.AuxNs4458

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86 aux_sym_10207.aux_sym_86.MeasureZmodNs111

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem eq_of_zmod_nnreal_lem_34 (g : auxDef_4947) (P : Nat.Primes) (ρ₀ : ℝ≥0) (A : aux_sym_1797 → ∀ α, ZMod (Q α)) (hA : Loc A) :
    g • zmodNnrealFinsetDef_23 (w := w) P ρ₀ A = zmodNnrealFinsetDef_23 (w := w) P ρ₀ (aux_decl_574 g A) := by
  unfold zmodNnrealFinsetDef_23
  rw [aux_sym_5795, eq_of_finset_lem_52, smul_comm, aux_sym_7913 g hA]
  congr 2
  funext i
  rw [aux_sym_7913 g (Z := fun o => zmodDef_88 i (A o)) (hA.comp (zmodDef_88 i))]
  rfl

theorem aux_eq_lem_5160 {X : Type} [MetricSpace X] [aux_sym_10020 X] [MulAction auxDef_4947 X] [IsIsometricSMul auxDef_4947 X] (g : auxDef_4947)
    (x : X) (h0 : g • (0 : X) = 0) : aux_sym_2804 (g • x) = aux_sym_2804 x := by
  have h := dist_smul g x 0
  rw [h0] at h
  simpa [aux_sym_2804] using h

theorem dist_sqrt_le_of_zmod_lem_2 (P : Nat.Primes) (ρ₀ : ℝ≥0) (X : aux_sym_1797 → ∀ α, ZMod (Q' α)) (A₁ A₂ : aux_sym_1797 → ∀ α, ZMod (Q α))
    (h₁ : AuxNs2909 (aux_sym_352 X A₁)) (h₂ : AuxNs2909 (aux_sym_352 X A₂)) {I I₁ : Finset aux_sym_247} (hd : Disjoint I I₁)
    (hI : DependsOn (aux_sym_352 X A₁) (I : Set aux_sym_247)) (hI₁ : DependsOn A₂ (I₁ : Set aux_sym_247)) :
    dist (zmodNnrealFinsetDef_23 (w := w) P ρ₀ A₁) (zmodNnrealFinsetDef_23 (w := w) P ρ₀ A₂) ≤
      Real.sqrt 2 * aux_sym_2804 (zmodNnrealFinsetDef_23 (w := w) P ρ₀ A₁) := by
  have hA₁ : AuxNs2909 A₁ := AuxNs2909.snd h₁
  have hA₂ : AuxNs2909 A₂ := AuxNs2909.snd h₂
  have hL₁ : Loc A₁ := hA₁.1
  obtain ⟨g, hg⟩ := AuxNs2909.conj hA₁ hA₂
  set y₁ := zmodNnrealFinsetDef_23 (w := w) P ρ₀ A₁ with hy₁
  set y₂ := zmodNnrealFinsetDef_23 (w := w) P ρ₀ A₂ with hy₂
  have hgy : g • y₁ = y₂ := by rw [hy₁, eq_of_zmod_nnreal_lem_34 g P ρ₀ A₁ hL₁, hg]
  have hn : aux_sym_2804 y₂ = aux_sym_2804 y₁ := by rw [← hgy]; exact aux_eq_lem_5160 g y₁ (aux_sym_9332 g)
  have hfix : aux_sym_34 A₁ y₁ := fun g' hg' => by rw [hy₁, eq_of_zmod_nnreal_lem_34 g' P ρ₀ A₁ hL₁, hg']
  have hind : Indep (aux_sym_352 X A₁) A₂ := of_finset_lem_76 hI hI₁ hd
  have hsnd : auxDef_10189 A₁ (aux_sym_352 X A₁) := fun _ _ h => congrArg Prod.snd h
  have aux_sym_10077 : ∀ i, aux_sym_6129 y₁ (aux_sym_9505 (w.core P).W' fun o => zmodDef_88 i (A₂ o)) = 0 := fun i =>
    (aux_eq_zero_lem_205 (hind.mono hsnd (fun _ _ h => congrArg (zmodDef_88 i) h)) hfix).2
  have hlast : aux_sym_6129 y₁ (aux_sym_9505 (w.core P).W' A₂) = 0 := (aux_eq_zero_lem_205 (hind.mono hsnd (fun _ _ h => h)) hfix).2
  have hip : 0 ≤ aux_sym_6129 y₁ y₂ := by
    have e1 := aux_lem_27896 y₁ (aux_sym_4518 (Finset.range r) fun i => aux_sym_9505 (w.core P).W' fun o => zmodDef_88 i (A₂ o))
      (ρ₀ • aux_sym_9505 (w.core P).W' A₂)
    have e2 := aux_sym_4249.aux_sym_1256.sum_lem_175 y₁ (Finset.range r) fun i => aux_sym_9505 (w.core P).W' fun o => zmodDef_88 i (A₂ o)
    have aux_sym_7858 : aux_sym_6129 y₁ (ρ₀ • aux_sym_9505 (w.core P).W' A₂) = 0 := by
      have := aux_sym_3973 1 ρ₀ y₁ (aux_sym_9505 (w.core P).W' A₂)
      rw [one_smul, hlast] at this
      simpa using this
    have aux_sym_755 : ∑ i ∈ Finset.range r, aux_sym_6129 y₁ (aux_sym_9505 (w.core P).W' fun o => zmodDef_88 i (A₂ o)) = 0 :=
      Finset.sum_eq_zero fun i _ => aux_sym_10077 i
    have aux_sym_6595 : y₂ = (aux_sym_4518 (Finset.range r) fun i => aux_sym_9505 (w.core P).W' fun o => zmodDef_88 i (A₂ o)) ⊞₂
      ρ₀ • aux_sym_9505 (w.core P).W' A₂ := rfl
    rw [aux_sym_6595]
    linarith
  have aux_sym_5488 := dist_lem y₁ y₂
  have hsq : dist y₁ y₂ ^ 2 ≤ (Real.sqrt 2 * aux_sym_2804 y₁) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), aux_sym_5488, hn]
    linarith
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (aux_sym_6881 _))).2

end aux_sym_10207.aux_sym_86.AuxNs4458
