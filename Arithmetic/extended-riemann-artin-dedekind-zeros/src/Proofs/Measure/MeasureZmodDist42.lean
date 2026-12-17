module

public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.ZMod.ZmodLogSqrtLe2
public import Proofs.Metric.DistLogNnreal9
public import Proofs.Matrix.MatrixDetZmod19
public import Proofs.Finset.NnrealFinsetListMem
public import Proofs.Metric.DistNnrealEq6
public import Proofs.ZMod.ZmodNnreal9
public import Proofs.ZMod.ZmodFinsetCard20
public import Proofs.Finset.LogNnrealFinsetEq2
public import Proofs.Measure.MeasureZmodNnrealLe
public import Proofs.Metric.DistNnrealEqZero2
public import Proofs.Metric.DistNnrealFinsetEqZero
public import Proofs.Topology.PrimeFilterDistEqZero2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4287.MeasureZmodNs39

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def auxDef_2514 {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

def zmodDef_128 {σ : Type} {q v : σ → ℕ} (Ω : σ → ℕ) (P : ℕ) (α : σ)
    (p : (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) : ZMod P × ℕ × Fin (v α) :=
  (((p.1 α).val : ZMod P), (p.1 α).val / Ω α, p.2 α)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q v : σ → ℕ} [∀ α, NeZero (q α)]

theorem of_zmod_lem_242 (Ω : σ → ℕ) (P : ℕ) {E : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))}
    (hE : AuxNs2909 E) : AuxNs2970 fun α ω => zmodDef_128 Ω P α (E ω) := by
  have h1 : AuxNs2909 fun ω α => ((E ω).1 α, (E ω).2 α) := aux_sym_1069.aux_lem_17925 hE (auxDef_2514 _ _)
  have h2 : AuxNs2970 fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((aux_iff_lem_1763 (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact aux_lem_30452 h2 fun α (p : ZMod (q α) × Fin (v α)) => (((p.1).val : ZMod P), p.1.val / Ω α, p.2)

theorem zmod_of_nnreal_lem_9 (A : aux_sym_279) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0) :
    AuxStruct273 (fun E : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, Fin (v α)) =>
      aux_sym_9833.aux_sym_4646 A.toAuxStruct53 (fun α ω => zmodDef_128 Ω P α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => zmodDef_128 Ω P α (E ω) := fun α => hE.1.comp (zmodDef_128 Ω P α)
    unfold aux_sym_9833.aux_sym_4646
    rw [eq_of_finset_lem_52]
    congr 1
    funext α
    rw [smul_comm g (s α), aux_sym_7913 g (hL α)]
    rfl
  · exact aux_lem_25551 A.prod (eq_zero_of_nnreal_lem_7 (fun α => hE.1.comp (zmodDef_128 Ω P α)) s)

theorem of_zmod_nnreal_lem_17 (A : aux_sym_279) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0)
    {E : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))} (hE : AuxNs2909 E) :
    AuxNs6591 A (aux_sym_9833.aux_sym_4646 A.toAuxStruct53 (fun α ω => zmodDef_128 Ω P α (E ω)) s) :=
  DistNnrealNs6.of_nnreal_lem_165 _ (of_zmod_lem_242 Ω P hE) s

theorem finset_eq_lem_108 (w : AuxNs1686) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : σ × ι → Type}
    {Z : ∀ k, aux_sym_1797 → Γ k} (aux_sym_5944 : AuxNs2970 Z) (u : σ × ι → w.A.M.F)
    (hu : ∀ k, (u k).aux_sym_181 = 0 ∧ aux_sym_34 (Z k) (u k)) :
    aux_sym_4518 Finset.univ u = aux_sym_4518 Finset.univ fun i => aux_sym_4518 Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 aux_sym_5944 (x := u) fun k => ⟨aux_lem_25551 w.A.prod (hu k).1, (hu k).2⟩
  exact finset_eq_lem_45 hK u hmem


theorem zmod_dist_eq_zero_lem_3 (hH : expNnrealDef_4) : ∃ c : ℕ, ∀ (w : AuxNs1686), distDef_18 w.A →
    ∀ (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → AuxNs38 g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).AuxNs1162 (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.AuxNs3805 sc (q α) (S α).aux_sym_3831) (R D ε' ζ : ℝ), 1 ≤ R →
      (∀ X : ∀ α, aux_sym_1797 → ZMod (q α), AuxNs2909 (fun ω α => X α ω) →
        ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (w.nnrealFinsetDef J X) ≤ ε') →
      (∀ X : ∀ α, aux_sym_1797 → ZMod (q α), AuxNs2909 (fun ω α => X α ω) → aux_sym_2804 (w.nnrealFinsetDef J X) ≤ ζ) →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (aux_sym_3442 : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ aux_sym_3442 P) →
      (∀ P, 0 ≤ aux_sym_3442 P) → (∀ P, aux_sym_3442 P ≤ g.β * sc.T) →
    ∀ (N : ℕ), 1 ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1), AuxNs2909 (fun ω k => X k ω) →
    ∀ ν : aux_sym_279.AuxNs3 w.A, ν.supp = Ps →
      (∀ P ∈ Ps, ν.n P = (w.A.pl P).aux_sym_344 (aux_sym_4518 Finset.univ fun k : σ × Fin N =>
        (s k.1 P).toNNReal • aux_sym_9505 w.A.toAuxStruct53
          (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)))) →
    ∃ y : w.A.M.F, IsRat w.d y (2 * (N * (R + 2)))
        (N * D + N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ)) ∧
      dist y (w.nnrealFinsetDef (fun k : σ × Fin N => J k.1) X) ≤ √N * ε' + 4 * N * δ ∧
      w.d.aux_sym_7532 ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (∑ α, ((S α).aux_sym_5421 (hi α) (s α P) P - g.β / (2 * sc.T)) -
            ε' * (10 * aux_sym_3442 P * √(Fintype.card σ * z))) -
          (√N * (ζ + ε') + 16 * N ^ 2 * δ) * (10 * aux_sym_3442 P * √(Fintype.card σ * z))) +
        N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) := by
  obtain ⟨c₀, h_step_5293⟩ := log_sqrt_lem hH (aux_sym_4519 hH)
  refine ⟨c₀, ?_⟩
  intro w hI sc g h_step_4520 σ _ _ h_step_52940 S h_step_24276 hi h_step_26655 q _ z hq hqz h_step_36618 J R D ε' ζ hR1 h_step_48060 hζ Ω h_step_12600 h_step_50877 h_step_27604
    Ps h_step_54952 s aux_sym_3442 hs h_step_35520 h_step_35554 h_step_17475 N hN1 δ hδ hδ1 X hU ν hνs h_step_47822
  have h_step_27208 : ∀ α, Real.log (((fun _ : σ => (1 : ℕ)) α : ℕ) : ℝ) ≤ z := by
    intro α
    have aux_sym_1386 : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    simp only [Nat.cast_one, Real.log_one]
    exact le_trans (Real.log_nonneg aux_sym_1386) (hqz α)
  let aux_sym_7616 : (aux_sym_1797 → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w.nnrealFinsetDef J fun α ω => E ω α
  let tt : Nat.Primes → (aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ _ : σ, Fin 1)) → w.A.M.F := fun P E =>
    aux_sym_9833.aux_sym_4646 w.A.toAuxStruct53 (fun α ω => zmodDef_128 (v := fun _ => 1) Ω (P : ℕ) α (E ω))
      fun α => (s α P).toNNReal
  let γ : Nat.Primes → ℝ := fun P => ∑ α, ((S α).aux_sym_5421 (hi α) (s α P) P - g.β / (2 * sc.T))
  let ϱ : Nat.Primes → ℝ := fun P => 10 * aux_sym_3442 P * Real.sqrt (Fintype.card σ * z)
  have h_step_2030 : ∀ P : Nat.Primes, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (aux_sym_1797 → Θ) → w.A.M.F),
      Eqv r ∧ (∀ G, AuxNs2909 G → (r G).aux_sym_181 = 0) ∧ (P ∈ Ps → ∀ (E : aux_sym_1797 → ∀ α, ZMod (q α))
        (E' : aux_sym_1797 → ∀ _ : σ, Fin 1) (G : aux_sym_1797 → Θ), AuxNs2909 (aux_sym_352 (aux_sym_352 E E') G) →
        γ P ≤ (w.A.pl P).b (aux_sym_7616 E) ((w.A.pl P).aux_sym_344 (tt P (aux_sym_352 E E') ⊞₂ r G)) ∧
        aux_sym_2804 (tt P (aux_sym_352 E E') ⊞₂ r G) ≤ ϱ P ∧ aux_sym_2804 (r G) ≤ ϱ P) := by
    intro P
    by_cases hP : P ∈ Ps
    · obtain ⟨Θ, aux_sym_7635, aux_sym_4725, r, hr, hr0, hm⟩ := h_step_5293 w sc g h_step_4520 σ h_step_52940 S h_step_24276 hi h_step_26655 q z hq hqz h_step_36618 J Ω h_step_12600
        h_step_50877 h_step_27604 P (h_step_54952 P hP) (fun α => s α P) (aux_sym_3442 P) (fun α => hs α P) (fun α => h_step_35520 α P) (h_step_35554 P)
        (h_step_17475 P) (fun _ => 1) h_step_27208
      exact ⟨Θ, aux_sym_7635, aux_sym_4725, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · have hP2 : ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℝ) ≤ sc.T := by
        show ((2 : ℕ) : ℝ) ≤ sc.T
        norm_num
        linarith [sc.aux_sym_5686]
      obtain ⟨Θ, aux_sym_7635, aux_sym_4725, r, hr, hr0, -⟩ := h_step_5293 w sc g h_step_4520 σ h_step_52940 S h_step_24276 hi h_step_26655 q z hq hqz h_step_36618 J Ω h_step_12600
        h_step_50877 h_step_27604 ⟨2, Nat.prime_two⟩ hP2 (fun α => s α P) (aux_sym_3442 P) (fun α => hs α P) (fun α => h_step_35520 α P)
        (h_step_35554 P) (h_step_17475 P) (fun _ => 1) h_step_27208
      exact ⟨Θ, aux_sym_7635, aux_sym_4725, r, hr, hr0, fun h => absurd h hP⟩
  choose Θ h_step_43354 iN r hr hr0 hm using h_step_2030
  let _ : ∀ P, Fintype (Θ P) := h_step_43354
  have _ : ∀ P, Nonempty (Θ P) := iN
  let aux_sym_2741 : Fin N → aux_sym_1797 → ∀ α, ZMod (q α) := fun i ω α => X (α, i) ω
  let h_step_16142 : Fin N → aux_sym_1797 → ∀ _ : σ, Fin 1 := fun _ _ _ => 0
  let aux_sym_2971 : (∀ k : σ × Fin N, ZMod (q k.1)) ≃ (Fin N → (∀ α, ZMod (q α)) × (∀ _ : σ, Fin 1)) :=
    { toFun := fun f i => (fun α => f (α, i), fun _ => 0)
      invFun := fun F k => (F k.2).1 k.1
      left_inv := fun _ => rfl
      right_inv := fun F => funext fun i => Prod.ext rfl (funext fun _ => Subsingleton.elim _ _) }
  have hUs : AuxNs2909 fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω) := aux_sym_1069.aux_lem_17925 hU aux_sym_2971
  have h_step_22528 := (aux_iff_lem_1763 (E := fun k ω => X k ω)).mp hU
  have h_step_6856 : ∀ k, AuxNs2909 (X k) := h_step_22528.1
  have h_step_13830 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).aux_sym_344 (aux_sym_4518 Finset.univ fun i => tt P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) := by
    intro P hP
    have hreg := finset_eq_lem_108 w h_step_22528.2 (fun k : σ × Fin N => (s k.1 P).toNNReal •
      aux_sym_9505 w.A.toAuxStruct53 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) fun k =>
        ⟨((aux_lem_23461 (A := w.A) ((h_step_22528.1 k).1.comp
          fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1))).smul _).aux_sym_8397,
        (aux_lem_5172 _).1.smul _ _ ((aux_sym_9660 ((h_step_22528.1 k).1.comp
          fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1))).mono fun ω ω' e =>
            congrArg (fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1)) e)⟩
    have aux_sym_7472 : ∀ i, (aux_sym_4518 Finset.univ fun α => (s α P).toNNReal • aux_sym_9505 w.A.toAuxStruct53
        (fun ω => (((X (α, i) ω).val : ZMod (P : ℕ)), (X (α, i) ω).val / Ω α))) =
        tt P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) := by
      intro i
      show _ = aux_sym_4518 Finset.univ fun α => (s α P).toNNReal • aux_sym_9505 w.A.toAuxStruct53
        (fun ω => zmodDef_128 (v := fun _ => 1) Ω (P : ℕ) α (aux_sym_2741 i ω, h_step_16142 i ω))
      congr 1
      funext α
      congr 1
      apply aux_eq_lem_12077
      all_goals intro ω ω' e
      all_goals first
        | (have e1 : ((X (α, i) ω).val : ZMod (P : ℕ)) = ((X (α, i) ω').val : ZMod (P : ℕ)) :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ × Fin 1 => t.1) e
           have e2 : (X (α, i) ω).val / Ω α = (X (α, i) ω').val / Ω α :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ × Fin 1 => t.2.1) e
           exact Prod.ext e1 e2)
        | (have e1 : ((X (α, i) ω).val : ZMod (P : ℕ)) = ((X (α, i) ω').val : ZMod (P : ℕ)) :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ => t.1) e
           have e2 : (X (α, i) ω).val / Ω α = (X (α, i) ω').val / Ω α :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ => t.2) e
           exact Prod.ext e1 (Prod.ext e2 (Subsingleton.elim _ _)))
    rw [h_step_47822 P hP, hreg]
    congr 1
    exact congrArg (aux_sym_4518 Finset.univ) (funext aux_sym_7472)
  have h_step_20499 : w.nnrealFinsetDef (fun k : σ × Fin N => J k.1) X = aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i) :=
    finset_eq_lem_108 w h_step_22528.2 _ fun k => ⟨(J k.1).mean (X k) (h_step_6856 k), (J k.1).fix (X k) (h_step_6856 k)⟩
  have h_step_51467 : Eqv aux_sym_7616 := by
    intro g' E hE
    show g' • aux_sym_4518 Finset.univ _ = aux_sym_4518 Finset.univ _
    rw [eq_of_finset_lem_52]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((aux_iff_lem_1763 (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have h_step_34274 : ∀ E, AuxNs2909 E → (aux_sym_7616 E).aux_sym_181 = 0 := fun E hE =>
    w.eq_zero_of_finset_lem_37 Finset.univ _ fun α _ => (J α).mean _ ((aux_iff_lem_1763 (E := fun α ω => E ω α)).mp hE |>.1 α)
  obtain ⟨y, hy1, hy2, h_step_40754⟩ := aux_sym_182 w hI Θ Ps aux_sym_7616 h_step_51467 h_step_34274 (R := R) (D := D) (ε' := ε') (ζ := ζ) (δ := δ)
    hR1 hδ hδ1 (fun E hE => h_step_48060 (fun α ω => E ω α) hE) (fun E hE => hζ (fun α ω => E ω α) hE) tt
    (fun P => zmod_of_nnreal_lem_9 w.A Ω P _) (fun P E hE => of_zmod_nnreal_lem_17 w.A Ω P _ hE) r hr hr0 γ ϱ
    (fun P hP E E' G hG => (hm P hP E E' G hG).1) (fun P hP E E' G hG => (hm P hP E E' G hG).2) hN1 aux_sym_2741 h_step_16142
    hUs ν hνs h_step_13830
  refine ⟨y, hy1, ?_, h_step_40754⟩
  rw [h_step_20499]
  exact hy2

end aux_sym_10207.AuxNs4287.MeasureZmodNs39
