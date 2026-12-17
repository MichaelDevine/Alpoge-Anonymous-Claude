module
public import Proofs.Measure.MeasureSubgroupZmodLe10
public import Proofs.Measure.MeasurableMeasureIntegral118
public import Proofs.Measure.MeasureSubgroupZmodLe12
public import Proofs.Measure.MeasurableMeasureIntegral112
public import Proofs.Measure.MeasurableMeasureIntegrable164

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxStruct27
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone aux_sym_9833.AuxNs6633 aux_sym_9833.AuxNs1532

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {aux_sym_9860 : aux_sym_10109 D} {n : ℕ}
  {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset aux_sym_247}
  {G : Subgroup auxDef_4947} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → aux_sym_1797 → ℤ} {ε₁ δ' δ M η h_step_565 ζ ρ : ℝ}

private theorem log_le_of_nnreal_lem_4 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    aux_decl_156 p n a a ≤ n * (B ^ 2 * Real.log p) := by
  unfold aux_decl_156
  calc ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a i)) (aux_sym_9833.aux_sym_23 p (a i))
      = ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a i * a i)) (aux_sym_9833.aux_sym_23 p (fun _ => 1)) :=
        Finset.sum_congr rfl fun i _ => AuxNs5703.eq_of_nnreal_lem_327 fun μ _ => by simp
    _ ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ => AuxNs5703.le_of_nnreal_lem_186 (by positivity)
          (fun μ _ => by
            have h1 := ha i μ
            have h2 := (a i μ).2
            simp only [Pi.mul_apply, NNReal.coe_mul]
            nlinarith) (fun μ _ => by simp)
    _ = n * (B ^ 2 * Real.log p) := by simp

private theorem aux_le_lem_1399 {ι : Type} [Fintype ι] [Nonempty ι] (P : ι → Prop) [DecidablePred P]
    (a b c : ι → ℝ) (B C X Z : ℝ) (hC : 0 ≤ C)
    (aux_sym_2202 : ∀ x, P x → b x ≤ a x / 2 + (1 / 2) * (B + c x + C))
    (hR : (𝔼 x, if P x then a x else 0) ≤ (𝔼 x, if P x then b x else 0) + X)
    (hE : (𝔼 x, if P x then c x else 0) ≤ Z) :
    (𝔼 x, if P x then a x - B else 0) ≤ 2 * X + Z + C := by
  have h1 : ∀ x ∈ (Finset.univ : Finset ι), (if P x then a x - B else 0) ≤
      2 * (if P x then a x else 0) - 2 * (if P x then b x else 0) + (if P x then c x else 0) + C := by
    intro x _
    split_ifs with h
    · have := aux_sym_2202 x h
      linarith
    · linarith
  calc (𝔼 x, if P x then a x - B else 0)
      ≤ 𝔼 x, (2 * (if P x then a x else 0) - 2 * (if P x then b x else 0) + (if P x then c x else 0) + C) :=
        Finset.expect_le_expect h1
    _ = 2 * (𝔼 x, if P x then a x else 0) - 2 * (𝔼 x, if P x then b x else 0) +
          (𝔼 x, if P x then c x else 0) + C := by
        rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Finset.expect_sub_distrib,
          ← Finset.mul_expect, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
    _ ≤ 2 * X + Z + C := by linarith

private theorem aux_le_lem_10486 {k t lam M δ ζ ε₁ ρ L : ℝ} (hk : 3 ≤ k) (ht : 1 ≤ t) (aux_sym_6910 : lam = k * t)
    (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hε0 : 0 ≤ ε₁) (hε : ε₁ ≤ δ) (hL : L ≤ M) (hρ : 0 ≤ ρ) :
    2 * (k * (10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 + 8 * t * M ^ 2 * (13 * t * M ^ 2))) +
        1 / 2 * L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * lam ^ 2 * ρ) + 10 * lam ^ 2 * (32 * M ^ 3) * ε₁ ≤
      10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + k ^ 3 * ρ) := by
  subst aux_sym_6910
  have aux_sym_6142 : 0 < k := by linarith
  have aux_sym_9449 : 0 < t := by linarith
  have aux_sym_7333 : 0 < M := by linarith
  have h_step_35330 : M ≤ M ^ 4 := le_self_pow₀ hM (by norm_num)
  have h_step_47809 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have h_step_3046 : 0 ≤ M ^ 4 := by positivity
  have hA : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 := by positivity
  have h_step_23733 : 0 ≤ k * t ^ 2 * M ^ 4 := by positivity
  have h_step_2179 : 0 ≤ k ^ 2 * t * M ^ 4 := by positivity
  have hD : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by positivity
  have hR : 10 ^ 5 * (k * t) ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + k ^ 3 * ρ) =
      10 ^ 5 * (k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ)) + 10 ^ 5 * (k * t ^ 2 * M ^ 4) + 10 ^ 5 * (k ^ 2 * t * M ^ 4) +
        10 ^ 5 * (k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ) := by
    first | (field_simp; ring) | field_simp
  have aux_sym_9572 : 2 * (k * (10 ^ 4 * t * (k * t) * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 +
      8 * t * M ^ 2 * (13 * t * M ^ 2))) = 2 * 10 ^ 4 * (k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ)) +
        336 * (k * t ^ 2 * M ^ 4) := by ring
  have h_step_54353 : 0 ≤ t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ := by positivity
  have h3a : L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) ≤
      M * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) := mul_le_mul_of_nonneg_right hL h_step_54353
  have hX : M * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) =
      M * t ^ 2 + M * k ^ 2 + M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) := by ring
  have h_step_13057 : M * t ^ 2 ≤ k * t ^ 2 * M ^ 4 := by
    calc M * t ^ 2 ≤ M ^ 4 * t ^ 2 := mul_le_mul_of_nonneg_right h_step_35330 (sq_nonneg t)
      _ = 1 * (t ^ 2 * M ^ 4) := by ring
      _ ≤ k * (t ^ 2 * M ^ 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = k * t ^ 2 * M ^ 4 := by ring
  have h_step_16821 : M * k ^ 2 ≤ k ^ 2 * t * M ^ 4 := by
    calc M * k ^ 2 ≤ M ^ 4 * k ^ 2 := mul_le_mul_of_nonneg_right h_step_35330 (sq_nonneg k)
      _ = 1 * (k ^ 2 * M ^ 4) := by ring
      _ ≤ t * (k ^ 2 * M ^ 4) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = k ^ 2 * t * M ^ 4 := by ring
  have h_step_37123 : M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) ≤ k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by
    have aux_sym_9068 : k ^ 2 + 2 ≤ k ^ 3 := by nlinarith
    have h1 : M * (k ^ 2 + 2) ≤ M ^ 4 * k ^ 3 :=
      mul_le_mul h_step_35330 aux_sym_9068 (by positivity) h_step_3046
    calc M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) = M * (k ^ 2 + 2) * ((k * t) ^ 2 * ρ) := by ring
      _ ≤ M ^ 4 * k ^ 3 * ((k * t) ^ 2 * ρ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by ring
  have aux_sym_2708 : 10 * (k * t) ^ 2 * (32 * M ^ 3) * ε₁ ≤ 320 * (k ^ 2 * t ^ 2 * M ^ 4 * δ) := by
    have h1 : M ^ 3 * ε₁ ≤ M ^ 4 * δ := mul_le_mul h_step_47809 hε hε0 h_step_3046
    calc 10 * (k * t) ^ 2 * (32 * M ^ 3) * ε₁ = 320 * ((k * t) ^ 2 * (M ^ 3 * ε₁)) := by ring
      _ ≤ 320 * ((k * t) ^ 2 * (M ^ 4 * δ)) := by gcongr
      _ = 320 * (k ^ 2 * t ^ 2 * M ^ 4 * δ) := by ring
  rw [hR, aux_sym_9572]
  have h_step_32836 : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * δ := by positivity
  have h_step_39185 : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ) := by positivity
  have h_step_50614 : 1 / 2 * L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) =
      1 / 2 * (L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ)) := by ring
  rw [h_step_50614]
  have h_step_26027 : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * ζ := by positivity
  linarith
open Classical in
theorem aux_le_lem_8380 (F : SubgroupZmodDistStruct aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_step_565 ζ ρ) :
    (𝔼 x : Fin k → Θ × G, if auxDef_8977 (subgroupZmodPrimeDef p (sl ∘ ν) G) (zmodPrimeDef_18 p N') x then
        aux_sym_2804 (finsetDef_241 p (subgroupZmodPrimeDef p (sl ∘ ν) G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e I₀ G (Lv ∘ ν)) x) ^ 2 -
          lam ^ 2 * (aux_decl_156 p n (nnrealDef_49 t lam e om) (nnrealDef_49 t lam e om) + aux_decl_156 p n (nnrealDef_77 e om) (nnrealDef_77 e om)) else 0) ≤
      10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ) := by
  haveI : Nonempty Θ := F.lifts.fld_2478
  have hy := F.hyps
  have aux_sym_799 : 1 ≤ t := F.ht
  have hM1 : 1 ≤ M := F.hM
  have aux_sym_9068 : (3 : ℝ) ≤ k := by exact_mod_cast F.aux_sym_9068
  have h_step_25947 : 0 ≤ ε₁ := F.aux_sym_6898.trans F.aux_sym_5513
  have h_step_36278 : ε₁ ≤ δ ^ 2 := by linarith [F.aux_sym_6355, F.hη, F.aux_sym_6897]
  have hδ1 : δ ≤ 1 := by nlinarith [F.hδ1, F.aux_sym_6035]
  have h_step_18562 : ε₁ ≤ 1 := h_step_36278.trans F.hδ1
  have h_step_7880 : ε₁ ≤ δ := h_step_36278.trans (by nlinarith [F.aux_sym_6035])
  have h_step_41741 : 0 ≤ lam := by rw [hy.aux_sym_2466]; positivity
  have hρ : 0 ≤ ρ := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (F.lifts.atom 0)
  have h_step_24703 : ∀ (a : ℕ → ℝ → ℝ≥0), (∀ i μ, (a i μ : ℝ) ≤ S + n + 2) → ∀ i μ, (a i μ : ℝ) ≤ 4 * M := by
    intro a ha i μ
    have := ha i μ
    linarith [F.hSM, F.hn]
  have h_step_8739 : ∀ (a : ℕ → ℝ → ℝ≥0), (∀ i μ, (a i μ : ℝ) ≤ S + n + 2) → aux_decl_156 p n a a ≤ 16 * M ^ 3 := by
    intro a ha
    refine (log_le_of_nnreal_lem_4 (by linarith) (h_step_24703 a ha)).trans ?_
    have := F.hnp
    nlinarith [sq_nonneg M]
  have h_step_42289 : aux_decl_156 p n (pS t lam e om n) (pS t lam e om n) + aux_decl_156 p n (aux_sym_6561 t lam e om n) (aux_sym_6561 t lam e om n) ≤
      32 * M ^ 3 := by
    have h1 := h_step_8739 _ fun i μ => (aux_le_lem_1851 hy i μ).1
    have h2 := h_step_8739 _ fun i μ => (aux_le_lem_1851 hy i μ).2.1
    linarith
  have h_step_49943 : 1 ≤ 32 * M ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hM1]
  have aux_sym_2202 : ∀ x : Fin k → Θ × G, auxDef_8977 (subgroupZmodPrimeDef p (sl ∘ ν) G) (zmodPrimeDef_18 p N') x →
      (∑ j, zmodNnrealDef_3 aux_sym_9860 n h_step_36706 h_step_26997 t lam e om F.T.β.η (subgroupZmodPrimeDef p (sl ∘ ν) G (x j))
          (finsetDef_241 p (subgroupZmodPrimeDef p (sl ∘ ν) G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e I₀ G (Lv ∘ ν)) x)) -
          (finsetDef_241 p (subgroupZmodPrimeDef p (sl ∘ ν) G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e I₀ G (Lv ∘ ν)) x).aux_sym_92 ≤
        aux_sym_2804 (finsetDef_241 p (subgroupZmodPrimeDef p (sl ∘ ν) G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e I₀ G (Lv ∘ ν)) x) ^ 2 / 2 +
          (1 / 2) * (lam ^ 2 * (aux_decl_156 p n (nnrealDef_49 t lam e om) (nnrealDef_49 t lam e om) + aux_decl_156 p n (nnrealDef_77 e om) (nnrealDef_77 e om)) +
            integralZmodNnrealDef (subgroupZmodPrimeDef_3 p (sl ∘ ν) G x) t lam e om n + 10 * lam ^ 2 * (32 * M ^ 3) * ε₁) := by
    intro x hx
    set w := finsetDef_241 p (subgroupZmodPrimeDef p (sl ∘ ν) G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e I₀ G (Lv ∘ ν)) x with hw
    let v : Fin k → OnePoint (ZMod p) := fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))
    have h_step_22216 : ∀ j, subgroupZmodPrimeDef p (sl ∘ ν) G (x j) = aux_sym_138 (K := aux_sym_7932 p) p (v j) := fun j => rfl
    have h_step_23809 : Function.Injective v := fun i j hij => hx.1 (by simp only [Function.comp_apply, h_step_22216, hij])
    have hsum : ∑ j, zmodNnrealDef_3 aux_sym_9860 n h_step_36706 h_step_26997 t lam e om F.T.β.η (subgroupZmodPrimeDef p (sl ∘ ν) G (x j)) w =
        ∑ u ∈ subgroupZmodPrimeDef_3 p (sl ∘ ν) G x, (AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p u)
          (t.toNNReal • zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_223 t lam e om n) (nnrealDef_66 t lam e om n) h_step_36706 h_step_26997 u) w - t * aux_sym_6129 F.T.β.η w) := by
      rw [subgroupZmodPrimeDef_3, Finset.sum_image (fun i _ j _ h => h_step_23809 h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [zmodNnrealDef_3, h_step_22216, Function.leftInverse_invFun (aux_sym_138 (K := aux_sym_7932 p) p).injective (v j)]
    have hN : (subgroupZmodPrimeDef_3 p (sl ∘ ν) G x).card = k := by
      rw [subgroupZmodPrimeDef_3, Finset.card_image_of_injective _ h_step_23809]
      simp
    have hNN : Disjoint (subgroupZmodPrimeDef_3 p (sl ∘ ν) G x) (zmodFinsetDef_16 N') := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨c, hc, hcb, -⟩ := hx.2 j
      have hvc : v j = (c : OnePoint (ZMod p)) := (aux_sym_138 (K := aux_sym_7932 p) p).injective hc
      obtain ⟨c', hc', h_step_54258⟩ := Finset.mem_image.1 hu'
      have : c' = c := OnePoint.coe_injective (h_step_54258.trans hvc)
      exact hcb (this ▸ hc')
    have hinf : (OnePoint.infty : OnePoint (ZMod p)) ∉ subgroupZmodPrimeDef_3 p (sl ∘ ν) G x := by
      simp [subgroupZmodPrimeDef_3]
    have h_step_44836 : w.AuxNs1207 := (aux_lem_17755 p _ _).fin
    have hE := aux_le_lem_769 aux_sym_9860 F.hw hy F.aux_sym_4795 F.T hN hNN hinf h_step_49943 h_step_42289 h_step_25947 h_step_18562 w h_step_44836
    rw [hsum]
    exact hE
  have hR := sum_le_of_dist_lem_2 (subgroupZmodPrimeDef p (sl ∘ ν) G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e I₀ G (Lv ∘ ν)) (zmodPrimeDef_18 p N') k
    (zmodNnrealDef_3 aux_sym_9860 n h_step_36706 h_step_26997 t lam e om F.T.β.η) (ℓ := 8 * t * M ^ 2) (aux_sym_3989 := 13 * t * M ^ 2)
    (ε := 10 ^ 4 * t * lam * M ^ 4 * (δ + ζ)) (aux_le_lem_4457 F) (dist_le_lem_140 F) (by positivity)
    (by have := F.aux_sym_6035; have := F.aux_sym_4691; positivity) (fun w hw A' hA' => aux_le_lem_1302 F w hw A' hA')
  have hE := log_le_lem_103 F
  have key := aux_le_lem_1399 (fun x => auxDef_8977 (subgroupZmodPrimeDef p (sl ∘ ν) G) (zmodPrimeDef_18 p N') x)
    (fun x => aux_sym_2804 (finsetDef_241 p (subgroupZmodPrimeDef p (sl ∘ ν) G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e I₀ G (Lv ∘ ν)) x) ^ 2)
    (fun x => (∑ j, zmodNnrealDef_3 aux_sym_9860 n h_step_36706 h_step_26997 t lam e om F.T.β.η (subgroupZmodPrimeDef p (sl ∘ ν) G (x j))
          (finsetDef_241 p (subgroupZmodPrimeDef p (sl ∘ ν) G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e I₀ G (Lv ∘ ν)) x)) -
          (finsetDef_241 p (subgroupZmodPrimeDef p (sl ∘ ν) G) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e I₀ G (Lv ∘ ν)) x).aux_sym_92)
    (fun x => integralZmodNnrealDef (subgroupZmodPrimeDef_3 p (sl ∘ ν) G x) t lam e om n)
    (lam ^ 2 * (aux_decl_156 p n (nnrealDef_49 t lam e om) (nnrealDef_49 t lam e om) + aux_decl_156 p n (nnrealDef_77 e om) (nnrealDef_77 e om)))
    (10 * lam ^ 2 * (32 * M ^ 3) * ε₁) _ _ (by positivity) aux_sym_2202 hR hE
  refine key.trans ?_
  have := aux_le_lem_10486 aux_sym_9068 aux_sym_799 hy.aux_sym_2466 hM1 F.aux_sym_6035 F.aux_sym_4691 h_step_25947 h_step_7880 F.hnp hρ
  calc _ = 2 * (k * (10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 +
        8 * t * M ^ 2 * (13 * t * M ^ 2))) + 1 / 2 * (n * Real.log p) * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * lam ^ 2 * ρ) +
        10 * lam ^ 2 * (32 * M ^ 3) * ε₁ := by ring
    _ ≤ _ := this

end aux_sym_9833.Field.AuxNs305.AuxStruct27
