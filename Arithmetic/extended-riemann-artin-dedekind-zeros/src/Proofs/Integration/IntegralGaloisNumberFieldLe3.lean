module

public import Proofs.Galois.GaloisNumberFieldAlgHomLe41
public import Proofs.Galois.GaloisNumberFieldAlgHomLe
public import Proofs.Measure.MeasurableGaloisNumberFieldLe

@[expose] public section

namespace aux_sym_10207.AuxNs404

open aux_sym_9833 aux_sym_9833.Field.AuxNs305 aux_sym_10207.GaloisNumberFieldNs93
open scoped NNReal

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem card_le_lem_127 {G ι : Type} [Fintype G] [Fintype ι] (aux_sym_5829 : ι → G) (start : ι → ℕ)
    {η β l : ℝ} (hη : 0 < η) (hβ : 0 < β) (hl : 0 ≤ l) (hw : ∀ i, (start i : ℝ) * η + β ≤ l)
    (hd : ∀ i j, i ≠ j → aux_sym_5829 i = aux_sym_5829 j →
      (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) :
    (Fintype.card ι : ℝ) ≤ Fintype.card G * (l / β + 1) := by
  classical
  have key : ∀ a b : ι, (start a : ℝ) * η + β < start b * η →
      ⌊(start a : ℝ) * η / β⌋₊ < ⌊(start b : ℝ) * η / β⌋₊ := by
    intro a b hab
    have h0 : 0 ≤ (start a : ℝ) * η / β := by positivity
    have h1 : (start a : ℝ) * η / β + 1 ≤ (start b : ℝ) * η / β := by
      rw [div_add_one hβ.ne', div_le_div_iff_of_pos_right hβ]
      linarith
    calc ⌊(start a : ℝ) * η / β⌋₊ < ⌊(start a : ℝ) * η / β⌋₊ + 1 := Nat.lt_succ_self _
      _ = ⌊(start a : ℝ) * η / β + 1⌋₊ := (Nat.floor_add_one h0).symm
      _ ≤ ⌊(start b : ℝ) * η / β⌋₊ := Nat.floor_le_floor h1
  have aux_sym_3753 : ∀ g : G, (((Finset.univ.filter fun i => aux_sym_5829 i = g).card : ℕ) : ℝ) ≤ l / β + 1 := by
    intro g
    have aux_sym_5060 : ∀ i ∈ Finset.univ.filter (fun i => aux_sym_5829 i = g),
        ⌊(start i : ℝ) * η / β⌋₊ ∈ Finset.range (⌊l / β⌋₊ + 1) := by
      intro i _
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.floor_le_floor
      rw [div_le_div_iff_of_pos_right hβ]
      linarith [hw i]
    have hinj : Set.InjOn (fun i => ⌊(start i : ℝ) * η / β⌋₊)
        (Finset.univ.filter (fun i => aux_sym_5829 i = g) : Set ι) := by
      intro i hi j hj hij
      by_contra aux_sym_8036
      have hi' : aux_sym_5829 i = g := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      have hj' : aux_sym_5829 j = g := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
      rcases hd i j aux_sym_8036 (hi'.trans hj'.symm) with h | h
      · exact (key i j h).ne hij
      · exact (key j i h).ne hij.symm
    have hc := Finset.card_le_card_of_injOn _ (fun i hi => aux_sym_5060 i hi) hinj
    rw [Finset.card_range] at hc
    have hfl := Nat.floor_le (div_nonneg hl hβ.le)
    calc (((Finset.univ.filter fun i => aux_sym_5829 i = g).card : ℕ) : ℝ) ≤ ((⌊l / β⌋₊ + 1 : ℕ) : ℝ) := by
          exact_mod_cast hc
      _ ≤ l / β + 1 := by push_cast; linarith
  have hcard : Fintype.card ι = ∑ g : G, (Finset.univ.filter fun i => aux_sym_5829 i = g).card :=
    Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_coe.2 (Finset.mem_univ (aux_sym_5829 i)))
  rw [hcard, Nat.cast_sum]
  calc ∑ g : G, (((Finset.univ.filter fun i => aux_sym_5829 i = g).card : ℕ) : ℝ) ≤ ∑ _g : G, (l / β + 1) :=
        Finset.sum_le_sum fun g _ => aux_sym_3753 g
    _ = Fintype.card G * (l / β + 1) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

open Classical in
theorem alg_hom_exp_le_of_sqrt_lem (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (q : ℕ) [NeZero q] (D : AuxNs6532 F)
    {h_step_9047 K₀ c : ℕ} {B x h η β ε δ a' aux_sym_10696 A aux_sym_2428 aux_sym_5538 M : ℝ} (hx : 1 < x) (hg : g.β = h) (h_step_27380 : g.η = η)
    (hK : (g.K : ℝ) * η = Real.log x) (h_step_6258 : LogStruct10 D h_step_9047 K₀ η β) (hh : 0 < h)
    (hε : 0 < ε) (hδ : 0 < δ) (h_step_10688 : 0 ≤ aux_sym_2428) (aux_sym_7773 : 0 ≤ aux_sym_5538)
    (h_step_17143 : ∀ h' : ℝ, h ≤ h' → h' ≤ h * x → GaloisNumberFieldLogStruct w c B x sc h')
    (h_step_13601 : ∀ a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0, (∀ τ, AuxNs5949 sc.n (a τ)) → (∀ τ, g.AuxNs4445 (a τ)) →
      (∀ τ m μ, a τ m μ ≤ 1) → Nonempty (w.AuxNs3532 sc q a))
    (h_step_4009 : ∀ n : ℕ, x ^ ε ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ h' : ℝ, GaloisNumberFieldLogStruct w c B x sc h' →
      ∀ τ : L ≃ₐ[ℚ] L, ∀ J : ∀ ν : Fin (D.aux_sym_2312 n) ⊕ Fin (D.aux_sym_7990 n), w.AuxNs3532 sc ((fun _ => q) ν)
          fun τ' => aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (algHomDef_45 L (D.g n) (D.g' n) τ ν τ')) h' η,
        AuxNs1108 w J (x ^ a')
          (h' * (∑ ν : Fin (D.aux_sym_2312 n) ⊕ Fin (D.aux_sym_7990 n), ∑ τ' : L ≃ₐ[ℚ] L,
              aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (algHomDef_45 L (D.g n) (D.g' n) τ ν τ')) η n 0 h_step_9047) * Real.log q +
            D.aux_sym_2312 n * h' * n ^ 2 * (aux_sym_2428 * Real.log n + δ / 2 * Real.log x))
          (x ^ (-(A + 2))))
    (h_step_41077 : ∀ (ν β' : Type) [Fintype ν] [DecidableEq ν] [Fintype β'] [DecidableEq β'] (aux_sym_7739 : ν → β'),
      (Fintype.card ν : ℝ) ≤ x ^ aux_sym_10696 → (Fintype.card β' : ℝ) ≤ x ^ aux_sym_10696 →
      (∀ b, ((Finset.univ.filter fun n => aux_sym_7739 n = b).card : ℝ) ≤ x) →
      ∀ (start num : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ n τ j, ψ n τ j ≤ num n) → (∀ n, (num n : ℝ) ≤ x) →
      (∀ n τ (j : ℕ), β < ((j : ℝ) + 1) * η → ψ n τ j = 0) →
      (∀ n, (start n : ℝ) * η + β ≤ Real.log x) →
      (∀ n n', n ≠ n' → aux_sym_7739 n = aux_sym_7739 n' → ∀ τ, (∃ j, ψ n τ j ≠ 0) → (∃ j, ψ n' τ j ≠ 0) →
        (start n : ℝ) * η + β < start n' * η ∨ (start n' : ℝ) * η + β < start n * η) →
      ∀ D' : ℝ, ∀ J : ∀ n : ν, w.AuxNs3532 sc ((fun _ => q) n) fun τ' =>
          aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (auxDef_8130 g.K (start n) (ψ n τ'))) h η,
        AuxNs1108 w J (x ^ aux_sym_10696) D' (x ^ (-A)) →
        ∑ b, integralPrimeLogDef_2 (idealAlgHomPrimeDef L) K₀ (Real.log x) (algHomFinsetSumDef_9 L η aux_sym_7739 start ψ b) ≤
          D' / (h * x) - Real.log q * ∑ b, integralSumDef_3 (Real.log x) (algHomFinsetSumDef_9 L η aux_sym_7739 start ψ b) +
            ∑ b, (integralSumDef_3 (Real.log x) (algHomFinsetSumDef_9 L η aux_sym_7739 start ψ b) *
                aux_sym_127 (Real.log x) (algHomFinsetSumDef_9 L η aux_sym_7739 start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
              Real.log x ^ 2 * integralSumDef_3 (Real.log x) (algHomFinsetSumDef_9 L η aux_sym_7739 start ψ b)) +
            aux_sym_5538 * ∑ n, (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)) +
            Fintype.card β' / Real.sqrt x)
    (hKc : ∀ n : ℕ, 1 ≤ D.aux_sym_2312 n ∧ 2 * D.aux_sym_2312 n ≤ Fintype.card F)
    (hQ : ∀ n : ℕ, D.Q n = Fintype.card F / D.aux_sym_2312 n)
    (hBc : ∀ n : ℕ, (D.aux_sym_7990 n : ℝ) ≤ aux_sym_2428 * D.aux_sym_2312 n)
    (hgx : ∀ n t k, D.g n t k ≤ n) (h_step_41356 : (h_step_9047 : ℝ) * η + η ≤ β)
    (hβ : 0 < β) (hM : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (Real.log x / β + 1) ≤ M) (h_step_388 : M ≤ x)
    (aux_sym_3307 : M ≤ Fintype.card F)
    (h_step_40890 : M * (Fintype.card F : ℝ) ^ 2 * (1 + aux_sym_2428) * (2 * Real.log x * x ^ a' + 1) ≤ x ^ aux_sym_10696)
    (hT : M * (Fintype.card F : ℝ) ^ 2 * (1 + aux_sym_2428) * x ^ a' ≤ sc.T)
    (hxa : 1 ≤ x ^ a')
    (aux_sym_10160 : w.aux_sym_9065 ^ 10 ≤ sc.T) (h_step_13617 : w.aux_sym_9065 ≤ Real.log x) (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (h_step_1806 : 4 * Real.log x * (x ^ (-(A + 2)) + 1 / sc.T) ≤ x ^ (-A))
    (h_step_3460 : ∀ n : ℕ, x ^ ε ≤ n → (1 + aux_sym_2428) * (aux_sym_5538 + Fintype.card (L ≃ₐ[ℚ] L) ^ 2) ≤ Real.log n)
    (h_step_48049 : ∀ n : ℕ, x ^ ε ≤ n →
      Fintype.card (L ≃ₐ[ℚ] L) * aux_sym_2428 * Real.log x ^ 2 ≤ δ / 2 * Real.log x * n)
    (h_step_34055 : Real.log x ^ 2 ≤ x ^ ε)
    (h_step_33475 : Real.log x * sc.T ^ 3 / (h * x) + (1 + M * aux_sym_2428) / Real.sqrt x ≤ x ^ ε) :
    ∀ (ι : Type) [Fintype ι] (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ),
      (∀ i, x ^ ε ≤ num i ∧ (num i : ℝ) ≤ x ^ (0.9 : ℝ)) →
      (∀ i, (start i : ℝ) * η + β ≤ Real.log x) →
      (∀ i j, i ≠ j → aux_sym_5829 i = aux_sym_5829 j →
        (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) →
      integralPrimeLogDef_2 (idealAlgHomPrimeDef L) K₀ (Real.log x)
          (aux_decl_779 η (cardOptionSumDef_2 (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ) aux_sym_5829 num start) ≤
        integralSumDef_3 (Real.log x)
            (aux_decl_779 η (cardOptionSumDef_2 (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ) aux_sym_5829 num start) *
          aux_sym_127 (Real.log x)
            (aux_decl_779 η (cardOptionSumDef_2 (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ) aux_sym_5829 num start) /
            Fintype.card (L ≃ₐ[ℚ] L) +
        ∑ i, (num i : ℝ) ^ 2 * Real.exp (-((start i : ℝ) * η)) *
          ((aux_sym_2428 + 1) * Real.log (num i) + δ * Real.log x) +
        Real.exp (ε * Real.log x) * (1 + integralSumDef_3 (Real.log x)
          (aux_decl_779 η (cardOptionSumDef_2 (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ) aux_sym_5829 num start)) := by
  intro ι _ aux_sym_5829 num start hnum hstart hdisj
  classical
  have hx0 : 0 < x := by linarith
  have h_step_13788 : 0 < Real.log x := Real.log_pos hx
  have hη : 0 < η := h_step_6258.fld_2681
  have aux_sym_4939 : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have hM1 : 1 ≤ M :=
    le_trans (one_le_mul_of_one_le_of_one_le aux_sym_4939 (by linarith [div_pos h_step_13788 hβ])) hM
  have aux_sym_7333 : 0 ≤ M := by linarith
  have aux_sym_2568 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hF0 : (0 : ℝ) ≤ Fintype.card F := by linarith
  have aux_sym_4641 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := one_le_pow₀ aux_sym_2568
  have hxe : 1 ≤ x ^ ε := Real.one_le_rpow hx.le hε.le
  have h_step_54353 : 0 ≤ x ^ a' := by linarith
  have aux_sym_4786 : 0 ≤ sc.T := le_trans (by positivity) aux_sym_10160
  have h_step_10088 : (Fintype.card ι : ℝ) ≤ M :=
    (card_le_lem_127 aux_sym_5829 start hη hβ h_step_13788.le hstart hdisj).trans hM
  have h_step_34988 : Fintype.card ι ≤ Fintype.card F := by exact_mod_cast h_step_10088.trans aux_sym_3307
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h_step_34988
  have h_step_20709 : ∀ k, 1 ≤ num k := fun k => by
    have : (1 : ℝ) ≤ num k := hxe.trans (hnum k).1
    exact_mod_cast this
  have h_step_33177 : x ^ (0.9 : ℝ) ≤ x := by
    calc x ^ (0.9 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
      _ = x := Real.rpow_one x
  have h_step_39380 : ∀ k, (num k : ℝ) ≤ x := fun k => (hnum k).2.trans h_step_33177
  have hs : ∀ k, start k + h_step_9047 ≤ g.K := by
    intro k
    have h1 : ((start k : ℝ) + h_step_9047 + 1) * η ≤ (g.K : ℝ) * η := by
      calc ((start k : ℝ) + h_step_9047 + 1) * η = (start k : ℝ) * η + ((h_step_9047 : ℝ) * η + η) := by ring
        _ ≤ Real.log x := by linarith [hstart k, h_step_41356]
        _ = (g.K : ℝ) * η := hK.symm
    have h2 : (start k : ℝ) + h_step_9047 + 1 ≤ g.K := le_of_mul_le_mul_right h1 hη
    have : start k + h_step_9047 + 1 ≤ g.K := by exact_mod_cast h2
    omega
  have h_step_21179 : ∀ k, D.Q (num k) * D.aux_sym_2312 (num k) ≤ Fintype.card F := fun k => by
    rw [hQ]; exact Nat.div_mul_le_self _ _
  have h_step_20208 : ∀ (f : ι → ℝ) (c : ℝ), 0 ≤ c → (∀ k, f k ≤ c) → ∑ k, f k ≤ M * c := by
    intro f c hc hf
    calc ∑ k, f k ≤ ∑ _k : ι, c := Finset.sum_le_sum fun k _ => hf k
      _ = Fintype.card ι * c := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ M * c := mul_le_mul_of_nonneg_right h_step_10088 hc
  have hper : ∀ k, (Fintype.card F : ℝ) * ((D.Q (num k) : ℝ) * ((D.aux_sym_2312 (num k) : ℝ) +
        (D.aux_sym_7990 (num k) : ℝ))) ≤ (Fintype.card F : ℝ) ^ 2 * (1 + aux_sym_2428) ∧
      (Fintype.card F : ℝ) * ((D.Q (num k) : ℝ) * (D.aux_sym_7990 (num k) : ℝ)) ≤
        (Fintype.card F : ℝ) ^ 2 * aux_sym_2428 ∧
      (Fintype.card F : ℝ) * (D.Q (num k) : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by
    intro k
    have hB := hBc (num k)
    have hq : (D.Q (num k) : ℝ) * D.aux_sym_2312 (num k) ≤ Fintype.card F := by exact_mod_cast h_step_21179 k
    have hK1 : (1 : ℝ) ≤ D.aux_sym_2312 (num k) := by exact_mod_cast (hKc (num k)).1
    have h_step_17208 : (0 : ℝ) ≤ D.Q (num k) := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_left hB (mul_nonneg hF0 h_step_17208)
    have e2 := mul_le_mul_of_nonneg_left hq hF0
    have aux_sym_7858 := mul_le_mul_of_nonneg_left hq (mul_nonneg hF0 h_step_10688)
    have aux_sym_755 := mul_le_mul_of_nonneg_left hK1 (mul_nonneg hF0 h_step_17208)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have h_step_40155 : (Fintype.card (auxDef_5289 D num) : ℝ) ≤ M * ((Fintype.card F : ℝ) ^ 2 * (1 + aux_sym_2428)) := by
    rw [card_sum_lem_21]; push_cast
    exact h_step_20208 _ _ (mul_nonneg (sq_nonneg _) (by linarith)) fun k => (hper k).1
  have h_step_21567 : (Fintype.card (auxDef_7959 D num) : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 * (1 + M * aux_sym_2428) := by
    rw [card_sum_lem_4]; push_cast
    have := h_step_20208 _ _ (mul_nonneg (sq_nonneg _) h_step_10688) fun k => (hper k).2.1
    linarith
  have h_step_31628 : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) ≤
      M * (Fintype.card F : ℝ) ^ 2 := by
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]; push_cast
    exact h_step_20208 _ _ (sq_nonneg _) fun k => (hper k).2.2
  have hP0 : 0 ≤ M * (Fintype.card F : ℝ) ^ 2 * (1 + aux_sym_2428) :=
    mul_nonneg (mul_nonneg aux_sym_7333 (sq_nonneg _)) (by linarith)
  have h_step_34892 : M * (Fintype.card F : ℝ) ^ 2 * (1 + aux_sym_2428) ≤
      M * (Fintype.card F : ℝ) ^ 2 * (1 + aux_sym_2428) * (2 * Real.log x * x ^ a' + 1) :=
    le_mul_of_one_le_right hP0 (by linarith [mul_nonneg h_step_13788.le h_step_54353])
  have h_step_23843 : (Fintype.card (auxDef_5289 D num) : ℝ) ≤ x ^ aux_sym_10696 := by linarith
  have h_step_52597 : (Fintype.card (auxDef_7959 D num) : ℝ) ≤ x ^ aux_sym_10696 := by
    have aux_sym_1340 := mul_le_mul_of_nonneg_right hM1 (sq_nonneg (Fintype.card F : ℝ))
    have aux_sym_10327 := mul_nonneg (mul_nonneg aux_sym_7333 (sq_nonneg (Fintype.card F : ℝ))) h_step_10688
    linarith
  have hN : (Fintype.card (auxDef_5289 D num) : ℝ) ≤ sc.T := by
    have := le_mul_of_one_le_right hP0 hxa
    linarith
  have hRT : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a' ≤ sc.T := by
    have aux_sym_6595 := mul_le_mul_of_nonneg_right h_step_31628 h_step_54353
    have aux_sym_8197 := mul_nonneg (mul_nonneg (mul_nonneg aux_sym_7333 (sq_nonneg (Fintype.card F : ℝ))) h_step_54353) h_step_10688
    linarith
  have h_step_21305 : ∀ k, h ≤ expDef_44 h η g.K (start k) h_step_9047 ∧
      expDef_44 h η g.K (start k) h_step_9047 ≤ h * x := by
    intro k
    have hz : (0 : ℤ) ≤ (g.K : ℤ) - start k - h_step_9047 := by have := hs k; omega
    have hz' : (((g.K : ℤ) - start k - h_step_9047 : ℤ) : ℝ) * η ≤ Real.log x := by
      rw [← hK]
      apply mul_le_mul_of_nonneg_right _ hη.le
      push_cast
      linarith [(Nat.cast_nonneg (start k) : (0 : ℝ) ≤ start k),
        (Nat.cast_nonneg h_step_9047 : (0 : ℝ) ≤ h_step_9047)]
    unfold expDef_44
    constructor
    · have : 0 ≤ (((g.K : ℤ) - start k - h_step_9047 : ℤ) : ℝ) * η :=
        mul_nonneg (by exact_mod_cast hz) hη.le
      exact le_mul_of_one_le_right hh.le (Real.one_le_exp this)
    · have := Real.exp_le_exp.2 hz'
      rw [Real.exp_log hx0] at this
      exact mul_le_mul_of_nonneg_left this hh.le
  have hsn : sc.n = ⌈x⌉₊ := (h_step_17143 h le_rfl (le_mul_of_one_le_right hh.le hx.le)).n_eq
  have h_step_9603 : ∀ (n : auxDef_5289 D num) (τ' : L ≃ₐ[ℚ] L),
      AuxNs5949 sc.n (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (auxDef_8130 g.K (start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047 n τ'))) h η) ∧
      g.AuxNs4445 (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (auxDef_8130 g.K (start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047 n τ'))) h η) ∧
      ∀ j μ, aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (auxDef_8130 g.K (start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047 n τ'))) h η j μ ≤ 1 := by
    intro n τ'
    have hbound : ∀ i, auxDef_8130 g.K (start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047 n τ') i ≤ num n.1 := by
      intro i
      unfold auxDef_8130
      split_ifs
      · exact le_of_alg_hom_lem_43 L D h_step_6258 num aux_sym_5829 n τ' _
      · exact Nat.zero_le _
    have hsupp : ∀ i, auxDef_8130 g.K (start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047 n τ') i ≠ 0 →
        0 ≤ i ∧ i < g.K := by
      intro i hi
      unfold auxDef_8130 at hi
      split_ifs at hi with hc
      · obtain ⟨hc1, aux_sym_514⟩ := hc
        constructor <;> omega
      · exact absurd rfl hi
    obtain ⟨h1, h2, h3⟩ := aux_le_lem_8006 g _ hbound hsupp
    rw [hg, h_step_27380] at h1 h2 h3
    refine ⟨?_, h2, h3⟩
    obtain ⟨a1, a2, a3, aux_sym_6438⟩ := h1
    refine ⟨a1, a2, a3, fun m hm => aux_sym_6438 m ?_⟩
    have : (num n.1 : ℝ) ≤ ⌈x⌉₊ := (h_step_39380 n.1).trans (Nat.le_ceil x)
    have : num n.1 ≤ ⌈x⌉₊ := by exact_mod_cast this
    omega
  obtain ⟨J⟩ : Nonempty (∀ n : auxDef_5289 D num, w.AuxNs3532 sc ((fun _ => q) n) fun τ' =>
      aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (auxDef_8130 g.K (start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047 n τ'))) h η) :=
    ⟨fun n => Classical.choice (h_step_13601
      (fun τ' => aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (auxDef_8130 g.K (start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047 n τ'))) h η)
      (fun τ' => (h_step_9603 n τ').1) (fun τ' => (h_step_9603 n τ').2.1) (fun τ' => (h_step_9603 n τ').2.2))⟩
  have h_step_48060 := card_sum_of_alg_hom_lem_3 L D (⇑e) num start aux_sym_5829 hh hη h_step_6258.g_supp h_step_6258.fld_141 hs w sc q
    (R := x ^ a') (ε := x ^ (-(A + 2)))
    (fun k => expDef_44 h η g.K (start k) h_step_9047 *
        (∑ ν : Fin (D.aux_sym_2312 (num k)) ⊕ Fin (D.aux_sym_7990 (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
          aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (algHomDef_45 L (D.g (num k)) (D.g' (num k)) (aux_sym_5829 k) ν τ'))
            η (num k) 0 h_step_9047) * Real.log q +
      D.aux_sym_2312 (num k) * expDef_44 h η g.K (start k) h_step_9047 * (num k : ℝ) ^ 2 *
        (aux_sym_2428 * Real.log (num k) + δ / 2 * Real.log x))
    (fun k J' => h_step_4009 (num k) (hnum k).1 (hnum k).2 _ (h_step_17143 _ (h_step_21305 k).1 (h_step_21305 k).2) (aux_sym_5829 k) J')
    hxa (Real.rpow_nonneg hx0.le _) hRT hN aux_sym_10160 hΛ J
  have h_step_31068 : 2 * w.aux_sym_9065 * (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a' + 1 ≤
      x ^ aux_sym_10696 := by
    have e1 : 2 * w.aux_sym_9065 * ((Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a') ≤
        2 * Real.log x * ((Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a') :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Nat.cast_nonneg _) h_step_54353)
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_31628 h_step_54353)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h_step_13788.le)
    have aux_sym_7858 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h_step_13788.le aux_sym_7333)
      (sq_nonneg (Fintype.card F : ℝ))) h_step_54353) h_step_10688
    have aux_sym_755 := mul_le_mul_of_nonneg_right hM1 (sq_nonneg (Fintype.card F : ℝ))
    have aux_sym_6595 := mul_nonneg (mul_nonneg aux_sym_7333 (sq_nonneg (Fintype.card F : ℝ))) h_step_10688
    linarith
  have h_step_35997 : 4 * w.aux_sym_9065 * (x ^ (-(A + 2)) + 1 / sc.T) ≤ x ^ (-A) := by
    have hnn : 0 ≤ x ^ (-(A + 2)) + 1 / sc.T :=
      add_nonneg (Real.rpow_nonneg hx0.le _) (div_nonneg zero_le_one aux_sym_4786)
    exact (mul_le_mul_of_nonneg_right (by linarith) hnn).trans h_step_1806
  have h_step_48947 := of_alg_hom_nnreal_lem_25 L h_step_48060 h_step_31068 le_rfl h_step_35997
  have h_step_47190 : ∀ (n : auxDef_5289 D num) (τ : L ≃ₐ[ℚ] L) (j : ℕ), β < ((j : ℝ) + 1) * η →
      algHomDef_137 L D num aux_sym_5829 h_step_9047 n τ j = 0 := by
    intro n τ j hj
    apply eq_zero_of_alg_hom_lem_39 L D h_step_6258 num aux_sym_5829
    by_contra hlt
    push_neg at hlt
    have h1 : j + 1 ≤ h_step_9047 := hlt
    have h2 : ((j : ℝ) + 1) ≤ h_step_9047 := by exact_mod_cast h1
    have := mul_le_mul_of_nonneg_right h2 hη.le
    linarith [h_step_6258.aux_sym_6851]
  have h_step_11342 := h_step_41077 (auxDef_5289 D num) (auxDef_7959 D num) (auxDef_4218 D (⇑e) num) h_step_23843 h_step_52597
    (fun b => le_trans (Nat.cast_le.2 (finset_card_le_lem_80 D (⇑e) num b)) (h_step_10088.trans h_step_388))
    (fun n => start n.1) (fun n => num n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047)
    (fun n τ j => le_of_alg_hom_lem_43 L D h_step_6258 num aux_sym_5829 n τ j) (fun n => h_step_39380 n.1) h_step_47190
    (fun n => hstart n.1)
    (fun n n' aux_sym_8036 hb τ h1 h2 => by
      obtain ⟨hk, aux_sym_2961, aux_sym_7560⟩ := ne_of_alg_hom_lem_6 L D (⇑e) num aux_sym_5829 h_step_9047 n n' aux_sym_8036 hb τ h1 h2
      exact hdisj n.1 n'.1 hk (aux_sym_2961.trans aux_sym_7560.symm))
    _ J h_step_48947
  have h_step_20283 := alg_hom_exp_le_lem_8 L D (⇑e) e.injective aux_sym_5829 num start (K := g.K) (h := h) (lq := Real.log q)
    (aux_sym_5538 := aux_sym_2428) (CC := aux_sym_5538) (aux_sym_5273 := aux_sym_2428) (δ := δ / 2) (aux_sym_9065 := w.aux_sym_9065 * sc.T ^ 3)
    h_step_6258 hx hK hs hh h_step_10688 aux_sym_7773 h_step_10688 (by linarith) h_step_20709 h_step_21179 (fun k => hBc (num k)) h_step_11342
  have hE : 0 ≤ integralSumDef_3 (Real.log x) (algHomDef_151 L D h_step_9047 η aux_sym_5829 num start) := by
    unfold integralSumDef_3
    exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg h_step_13788.le fun u _ =>
      mul_nonneg (le_of_alg_hom_lem_34 L D h_step_9047 η aux_sym_5829 num start τ u) (Real.exp_pos _).le
  have h_step_12338 : ∀ k, (num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
        (aux_sym_2428 * Real.log (num k) + δ / 2 * Real.log x +
          (1 + aux_sym_2428) * (aux_sym_5538 + Fintype.card (L ≃ₐ[ℚ] L) ^ 2)) +
      Fintype.card (L ≃ₐ[ℚ] L) * aux_sym_2428 * Real.log x ^ 2 * num k *
        Real.exp (-((start k : ℝ) * η)) ≤
      (num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
        ((aux_sym_2428 + 1) * Real.log (num k) + δ * Real.log x) := by
    intro k
    have h1 := h_step_3460 (num k) (hnum k).1
    have h2 := h_step_48049 (num k) (hnum k).1
    have hex := Real.exp_pos (-((start k : ℝ) * η))
    have aux_sym_1930 : (0 : ℝ) ≤ num k := Nat.cast_nonneg _
    have A1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg (num k : ℝ)) hex.le)
    have A2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg aux_sym_1930 hex.le)
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h_step_12338 k
  have h_step_88 := mul_le_mul_of_nonneg_right h_step_34055 hE
  have hlast : (w.aux_sym_9065 * sc.T ^ 3 / (h * x) + Fintype.card (auxDef_7959 D num) / Real.sqrt x) /
      (Fintype.card F : ℝ) ^ 2 ≤ x ^ ε := by
    have aux_sym_4641 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := one_le_pow₀ aux_sym_2568
    have hhx : 0 < h * x := mul_pos hh hx0
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    have aux_sym_9278 : 0 ≤ sc.T ^ 3 := pow_nonneg aux_sym_4786 3
    have a1 : w.aux_sym_9065 * sc.T ^ 3 / (h * x) ≤ Real.log x * sc.T ^ 3 / (h * x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_13617 aux_sym_9278) hhx.le
    have a3 : 0 ≤ Real.log x * sc.T ^ 3 / (h * x) := div_nonneg (mul_nonneg h_step_13788.le aux_sym_9278) hhx.le
    have aux_sym_8407 : w.aux_sym_9065 * sc.T ^ 3 / (h * x) / (Fintype.card F : ℝ) ^ 2 ≤
        Real.log x * sc.T ^ 3 / (h * x) :=
      (div_le_div_of_nonneg_right a1 (by positivity)).trans (div_le_self a3 aux_sym_4641)
    have aux_sym_6691 : (Fintype.card (auxDef_7959 D num) : ℝ) / Real.sqrt x / (Fintype.card F : ℝ) ^ 2 ≤
        (1 + M * aux_sym_2428) / Real.sqrt x := by
      rw [div_div, div_le_div_iff₀ (by positivity) hsx]
      linarith [mul_le_mul_of_nonneg_right h_step_21567 hsx.le]
    rw [add_div]
    linarith
  have h_step_7982 : Real.exp (ε * Real.log x) = x ^ ε := by rw [Real.rpow_def_of_pos hx0, mul_comm]
  have h_step_40867 : aux_decl_779 η (cardOptionSumDef_2 (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ) aux_sym_5829 num start =
      algHomDef_151 L D h_step_9047 η aux_sym_5829 num start := rfl
  rw [h_step_7982, h_step_40867]
  linarith

end aux_sym_10207.AuxNs404
