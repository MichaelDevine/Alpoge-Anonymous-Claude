module

public import Proofs.ZMod.ZmodPrimeNnreal47
public import Proofs.Measure.MeasurableMeasureIntegralEqZero7
public import Proofs.Measure.MeasureIntegralLinIndepEq2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10033 aux_sym_9833.Cone

section h_step_52404
variable {σ Γ : Type} [Fintype σ] [DecidableEq σ]

theorem aux_le_lem_6989 (F : aux_sym_1797 → σ → Γ) (hF : ∀ α, Loc fun ω => F ω α) : H F ≤ ∑ α, H fun ω => F ω α := by
  have key : ∀ s : Finset σ, H (fun ω (x : s) => F ω x) ≤ ∑ α ∈ s, H fun ω => F ω α := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hc : Loc fun _ : aux_sym_1797 => () := ⟨∅, fun _ _ _ => rfl⟩
      have h0 := log_card_le_lem_33 hc ()
      have hpr : aux_sym_297 (fun _ : aux_sym_1797 => () ≠ ()) = 0 := by simp [aux_sym_297]
      rw [hpr] at h0
      simp only [Real.binEntropy_zero, zero_mul, add_zero] at h0
      have h1 : H (fun ω (x : (∅ : Finset σ)) => F ω x) ≤ H fun _ : aux_sym_1797 => () :=
        aux_le_lem_9674 hc fun ω ω' _ => funext fun x => absurd x.2 (Finset.notMem_empty _)
      simpa using h1.trans h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hs : Loc fun ω (x : s) => F ω x := Loc.aux_decl_151 (Z := fun (x : s) ω => F ω x) fun x => hF x
      have h_step_55675 : auxDef_10189 (fun ω (x : (insert a s : Finset σ)) => F ω x)
          (aux_sym_352 (fun ω => F ω a) fun ω (x : s) => F ω x) := by
        intro ω ω' h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
        funext ⟨x, hx⟩
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact h1
        · exact congrFun h2 ⟨x, hx'⟩
      calc H (fun ω (x : (insert a s : Finset σ)) => F ω x)
          ≤ H (aux_sym_352 (fun ω => F ω a) fun ω (x : s) => F ω x) := aux_le_lem_9674 ((hF a).aux_sym_352 hs) h_step_55675
        _ ≤ H (fun ω => F ω a) + H (fun ω (x : s) => F ω x) := aux_le_lem_268 (hF a) hs
        _ ≤ _ := by linarith
  calc H F ≤ H (fun ω (x : (Finset.univ : Finset σ)) => F ω x) :=
        aux_le_lem_9674 (Loc.aux_decl_151 (Z := fun (x : (Finset.univ : Finset σ)) ω => F ω x) fun x => hF x)
          fun ω ω' h => funext fun α => congrFun h ⟨α, Finset.mem_univ α⟩
    _ ≤ _ := key _

theorem of_zmod_lem_68 {m : ℕ} [NeZero m] {i j : σ} (hij : i ≠ j) {E : σ → aux_sym_1797 → ZMod m}
    (hE : AuxNs2909 fun ω α => E α ω) (s : ZMod m) : AuxNs2909 fun ω α => zmodDef_11 E i j s α ω := by
  let e : (σ → ZMod m) ≃ (σ → ZMod m) :=
    { toFun := fun x => Function.update x i (x i + s * x j)
      invFun := fun x => Function.update x i (x i - s * x j)
      left_inv := fun x => by
        funext α
        by_cases h : α = i
        · subst h; simp [Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne h]
      right_inv := fun x => by
        funext α
        by_cases h : α = i
        · subst h; simp [Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne h] }
  have h := aux_lem_17925 hE e
  convert h using 1
  funext ω α
  by_cases h : α = i
  · subst h; simp [e, zmodDef_11, Function.update_of_ne hij.symm]
  · simp [e, zmodDef_11, Function.update_of_ne h]

end h_step_52404

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D)
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem dist_log_le_of_zmod_lem_4 {n : ℕ} (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, AuxNs5949 n (b α)) {ϱ : ℝ≥0}
    (h_step_2350 : ∀ α, ∀ μ ∈ aux_decl_165 p, b α 0 μ ≤ ϱ) {i j : σ} (hij : i ≠ j) {E E'' : σ → aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 fun ω α => E α ω) (h_step_311 : AuxNs2909 fun ω α => E'' α ω) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (h : ∀ (s : ZMod (p ^ n)) α, aux_sym_297 (fun ω => zmodDef_11 E i j s α ω ≠ zmodDef_11 E'' i j s α ω) ≤ ε)
    (s : ℤ) :
    dist (zmodNnrealDef_33 S n b E i j s) (zmodNnrealDef_33 S n b E'' i j s) ≤
      4 * ϱ * (√(Fintype.card σ) * aux_sym_2300 ε (n * Real.log p)) := by
  have h₁ := of_zmod_lem_68 hij hE (s : ZMod (p ^ n))
  have h₂ := of_zmod_lem_68 hij h_step_311 (s : ZMod (p ^ n))
  refine (dist_le_of_zmod_nnreal_lem_27 S hb h_step_2350 h₁ h₂).trans ?_
  gcongr
  rw [aux_sym_2300, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  have hloc : ∀ α, Loc fun ω => zmodDef_11 E i j (s : ZMod (p ^ n)) α ω -
      zmodDef_11 E'' i j (s : ZMod (p ^ n)) α ω := fun α =>
    (h₁.1.aux_sym_352 h₂.1).comp fun x : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) => x.1 α - x.2 α
  refine (aux_le_lem_6989 _ hloc).trans ?_
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) = n * Real.log p := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have aux_sym_5417 : 0 ≤ (n : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  calc ∑ α, H (fun ω => zmodDef_11 E i j (s : ZMod (p ^ n)) α ω - zmodDef_11 E'' i j (s : ZMod (p ^ n)) α ω)
      ≤ ∑ _α : σ, (Real.binEntropy ε + ε * (n * Real.log p)) := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine (log_card_le_lem_33 (hloc α) 0).trans ?_
        have hq : aux_sym_297 (fun ω => zmodDef_11 E i j (s : ZMod (p ^ n)) α ω -
            zmodDef_11 E'' i j (s : ZMod (p ^ n)) α ω ≠ 0) ≤ ε := by
          simpa only [ne_eq, sub_eq_zero] using h (s : ZMod (p ^ n)) α
        have aux_sym_2439 : 0 ≤ aux_sym_297 (fun ω => zmodDef_11 E i j (s : ZMod (p ^ n)) α ω -
            zmodDef_11 E'' i j (s : ZMod (p ^ n)) α ω ≠ 0) := by
          unfold aux_sym_297; exact MeasureTheory.measureReal_nonneg
        rw [hcard]
        gcongr
        exact Real.binEntropy_strictMonoOn.monotoneOn ⟨aux_sym_2439, by linarith⟩ ⟨hε, by linarith⟩ hq
    _ = Fintype.card σ * (Real.binEntropy ε + ε * (n * Real.log p)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem dist_sum_le_of_zmod_lem_4 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N z r) ^ 2 - aux_sym_2804 (aux_sym_312 p N z' r) ^ 2 ≤
      (∑ v ∈ N, dist (z v) (z' v)) * ∑ v ∈ N, (aux_sym_2804 (z v) + aux_sym_2804 (z' v)) := by
  have hd := AuxNs5099.dist_sum_le_lem_34 N r (z := z) (z' := z')
  have hn : ∀ y : OnePoint (ZMod p) → M.F, aux_sym_2804 (aux_sym_312 p N y r) ≤ ∑ v ∈ N, aux_sym_2804 (y v) := fun y => by
    have h := AuxNs5099.dist_sum_le_lem_34 N r (z := y) (z' := fun _ => 0)
    rw [AuxNs5099.aux_eq_zero_lem_2115] at h
    exact h
  have ha := hn z
  have hb := hn z'
  have h0 : 0 ≤ aux_sym_2804 (aux_sym_312 p N z' r) := dist_nonneg
  have h_step_51736 : 0 ≤ aux_sym_2804 (aux_sym_312 p N z r) := dist_nonneg
  have h_step_35581 : aux_sym_2804 (aux_sym_312 p N z r) - aux_sym_2804 (aux_sym_312 p N z' r) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
    have := dist_triangle (aux_sym_312 p N z r) (aux_sym_312 p N z' r) 0
    unfold aux_sym_2804
    linarith
  rw [Finset.sum_add_distrib]
  have hD : 0 ≤ ∑ v ∈ N, dist (z v) (z' v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  nlinarith [mul_le_mul_of_nonneg_right h_step_35581 (add_nonneg h_step_51736 h0), mul_le_mul_of_nonneg_left (add_le_add ha hb) hD]

end aux_sym_9833
