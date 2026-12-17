module

public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasureZmodPrime69
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMeasureZmodEq4
public import Proofs.Measure.MeasurableMeasureIntegrable86
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureIntegralLinIndepEq2
public import Proofs.Measure.MeasureFilterDistLe15

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs1474

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

omit [W.IsDense] in
theorem aux_sym_2129 {Γ : Type} (Z : aux_sym_1797 → Γ) : aux_sym_34 Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [aux_sym_10020.nnreal_eq_zero_lem_2]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [aux_sym_10020.nnreal_eq_zero_lem_2]

omit [Fact p.Prime] [W.IsDense] in
theorem of_nnreal_lem_237 {n : ℕ} {f : ℕ → ℝ → ℝ≥0} (hf : aux_sym_9833.AuxNs5949 n f) (t : ℝ≥0) :
    aux_sym_9833.AuxNs5949 n (t • f) := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hf
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hmono m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

omit [Fact p.Prime] [W.IsDense] in
theorem of_nnreal_lem_86 {n r : ℕ} {ω c : ℕ → ℝ → ℝ≥0} (hω : aux_sym_9833.AuxNs5949 n ω) (hc : aux_sym_9833.AuxNs5949 n c) :
    auxDef_3059 n (nnrealDef_190 r ω c) := by
  intro i
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hω
  obtain ⟨hm', ⟨B', hB'⟩, h_step_26193, hz'⟩ := hc
  refine ⟨fun m => ((hm m).const_smul _).add (hm' m), ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * B + B', fun m μ => ?_⟩,
    fun m μ => ?_, fun m h_step_15273 => ?_⟩
  · simp only [nnrealDef_190, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB m μ) (by positivity)) (hB' m μ)
  · simp only [nnrealDef_190, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (hmono m μ) (by positivity)) (h_step_26193 m μ)
  · funext μ
    simp [nnrealDef_190, hz m h_step_15273, hz' m h_step_15273]

open Classical in
theorem zmod_finset_le_of_nnreal_lem (S : aux_sym_10109 D) (hW : aux_sym_9833.auxDef_5356) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : aux_sym_1797 → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, aux_sym_9833.AuxNs5949 n (b β)) (hc : ∀ β, aux_sym_9833.AuxNs5949 n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ aux_decl_165 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K aux_sym_7733 : 𝔅 → aux_decl_584 r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (h_step_7753 : ∀ β i j μ, aux_sym_7733 β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * aux_sym_7793 r i).toNNReal * b β j μ)
    (ν : OnePoint (ZMod p) → ℤ) (h_step_31800 : ν (OnePoint.some 1) = 1) (h_step_38248 : ν (OnePoint.some 2) = 2)
    (h_step_12780 : ν (OnePoint.some 3) = 3) (s : ℤ) :
    aux_sym_2804 (aux_sym_312 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
            (fun v => aux_sym_4518 Finset.univ fun β => zmodDef_34 S n (a • K β) (fun ω => Z ω β) (ν v)) (OnePoint.some (s : ZMod p))) ^ 2 ≤ ∑ β, aux_sym_2804 (zmodDef_34 S n ((3 * a) • aux_sym_7733 β) (fun ω => Z ω β) s) ^ 2 := by
  set N : Finset (OnePoint (ZMod p)) := {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} with hN
  have hcan : ∀ v : OnePoint (ZMod p), ∃ k : AuxNs269, k.aux_sym_205 p = v := by
    intro v
    cases v with
    | infty => exact ⟨none, rfl⟩
    | coe x => exact ⟨some (x.val : ℤ), by simp [AuxNs269.aux_sym_205]⟩
  choose h_step_41872 h_step_6812 using hcan
  let ℓ : OnePoint (ZMod p) → AuxNs269 := fun v => if v ∈ N then some (ν v) else h_step_41872 v
  have hℓ : ∀ v, (ℓ v).aux_sym_205 p = v := by
    intro v
    by_cases aux_sym_6589 : v ∈ N
    · simp only [ℓ, if_pos aux_sym_6589]
      rw [hN] at aux_sym_6589
      simp only [Finset.mem_insert, Finset.mem_singleton] at aux_sym_6589
      rcases aux_sym_6589 with rfl | rfl | rfl
      · simp [AuxNs269.aux_sym_205, h_step_31800]
      · simp [AuxNs269.aux_sym_205, h_step_38248]
      · simp [AuxNs269.aux_sym_205, h_step_12780]
    · simp only [ℓ, if_neg aux_sym_6589]
      exact h_step_6812 v
  have h_step_5989 : ∀ β, AuxNs2909 (fun ω => Z ω β) := ((aux_iff_lem_1763 (E := fun β ω => Z ω β)).mp aux_sym_5944).1
  have h_step_33224 : ∀ β, a • K β = nnrealDef_190 r (a • b β) (a • c β) := by
    intro β
    funext i j μ
    simp only [Pi.smul_apply, nnrealDef_190, Pi.add_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, hK]
    ring
  have h_step_12115 : ∀ β, auxDef_3059 n (a • K β) := fun β => by
    rw [h_step_33224 β]
    exact of_nnreal_lem_86 (of_nnreal_lem_237 (hb β) a) (of_nnreal_lem_237 (hc β) a)
  let aux_sym_5829 : List 𝔅 → OnePoint (ZMod p) → W.M.F := fun l v =>
    (l.map fun β => zmodDef_34 S n (a • K β) (fun ω => Z ω β) (ν v)).foldr (· ⊞₂ ·) 0
  have hfix : ∀ (l : List 𝔅) {Y : Type} (Z' : aux_sym_1797 → Y), (∀ β ∈ l, auxDef_10189 (fun ω => Z ω β) Z') →
      ∀ v, aux_sym_34 Z' (aux_sym_5829 l v) := by
    intro l
    induction l with
    | nil => intro Y Z' _ v; exact aux_sym_2129 Z'
    | cons β l ih =>
      intro Y Z' hf v
      show aux_sym_34 Z' (zmodDef_34 S n (a • K β) (fun ω => Z ω β) (ν v) ⊞₂ aux_sym_5829 l v)
      exact AuxNs5947.aux_sym_459 ((aux_lem_4526 S (h_step_12115 β) (h_step_5989 β) (some (ν v))).mono (hf β (by simp)))
        (ih Z' (fun β' hβ' => hf β' (by simp [hβ'])) v)
  have key : ∀ l : List 𝔅, l.Nodup → aux_sym_2804 (aux_sym_312 p N (aux_sym_5829 l) (OnePoint.some (s : ZMod p))) ^ 2 ≤
      (l.map fun β => aux_sym_2804 (zmodDef_34 S n ((3 * a) • aux_sym_7733 β) (fun ω => Z ω β) s) ^ 2).sum := by
    intro l hl
    induction l with
    | nil =>
      show aux_sym_2804 (aux_sym_312 p N (fun _ => (0 : W.M.F)) (OnePoint.some (s : ZMod p))) ^ 2 ≤ 0
      rw [AuxNs5099.aux_eq_zero_lem_2115]
      simp
    | cons β l ih =>
      rw [List.nodup_cons] at hl
      have h_step_3434 : ∀ t : {x // x ∈ l}, t.1 ≠ β := fun t ht => hl.1 (ht ▸ t.2)
      have hind := AuxNs2909.aux_lem_20109 (E := fun β ω => Z ω β) aux_sym_5944 h_step_3434
      have hy : ∀ v ∈ N, aux_sym_34 (fun ω (t : {x // x ∈ l}) => Z ω t.1) (aux_sym_5829 l v) :=
        fun v _ => hfix l _ (fun β' hβ' ω ω' h => congrFun h ⟨β', hβ'⟩) v
      have h_step_54194 : aux_sym_312 p N (aux_sym_5829 (β :: l)) (OnePoint.some (s : ZMod p)) =
          aux_sym_312 p N (fun v => zmodDef_159 S n (nnrealDef_190 r (a • b β) (a • c β)) (fun ω => Z ω β) (ℓ v) ⊞₂ aux_sym_5829 l v)
            (OnePoint.some (s : ZMod p)) := by
        apply AuxNs5099.aux_eq_lem_16612
        intro v aux_sym_6589
        simp only [ℓ, if_pos aux_sym_6589]
        show zmodDef_34 S n (a • K β) (fun ω => Z ω β) (ν v) ⊞₂ aux_sym_5829 l v =
          zmodDef_34 S n (nnrealDef_190 r (a • b β) (a • c β)) (fun ω => Z ω β) (ν v) ⊞₂ aux_sym_5829 l v
        rw [h_step_33224 β]
      have h3 := finset_sum_le_of_zmod_lem_3 S hW hn (h_step_5989 β) hind N (fun _ => a • b β) (fun _ => a • c β)
        (fun _ => of_nnreal_lem_237 (hb β) a) (fun _ => of_nnreal_lem_237 (hc β) a) ℓ hℓ hy
        (OnePoint.some (s : ZMod p))
      have h4 := MeasurableMeasureNs56.finset_sum_le_of_zmod_lem_7 S hp (h_step_5989 β) ha (hb β) (hc β) (hb01 β) (hbs β) (aux_sym_7733 β)
        (h_step_7753 β) s
      rw [← hN] at h4
      rw [h_step_54194]
      simp only [List.map_cons, List.sum_cons]
      linarith [ih hl.2]
  have h_step_7688 := key Finset.univ.toList (Finset.nodup_toList _)
  rw [Finset.sum_map_toList] at h_step_7688
  exact h_step_7688

end aux_sym_10207.AuxNs214.AuxNs1474
