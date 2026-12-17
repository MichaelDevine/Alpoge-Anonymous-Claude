import Proofs.Prime.CoprimeLogCard
import Proofs.MvPolynomial.MvpolyExpLogLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_6479
open aux_sym_4249 aux_sym_4249.AuxNs1028 MvPolynomial E E.AuxStruct286
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

open aux_sym_5792 in
theorem zmod_prime_le_of_card_lem {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n b k : ℕ) (aux_sym_8036 : Nonempty ι)
    (h_step_32633 : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι * n ≤ b) (hk : 1 ≤ k) :
    ∃ s : AuxNs4096.AuxStruct286, s.A ≤ aux_decl_712 b n k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ aux_decl_712 b n k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (ζ : AuxNs5297 W n) (σ : ℝ)
      (E : G.AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      AuxNs4096.AuxNs124 ζ (σ ^ 2) → aux_sym_1256.AuxNs2909 (fun ω α => E α ω) → aux_decl_712 b n k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ aux_decl_712 b n k * G.zmodEvalDef s ζ E σ ∧ ∀ x x' : AuxNs4096.aux_sym_7815 (AuxNs4792 ι V), x.AuxNs366 (AuxNs4792.AuxNs149 k) →
        x'.AuxNs366 (AuxNs4792.AuxNs149 k) → aux_decl_877 x + aux_decl_877 x' ≤ k →
        |AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y x) (G.aux_sym_7206 s ζ E σ y x') - G.zmodEvalDef s ζ E σ * aux_sym_8177 p dep (s.N * σ) y x x'| ≤
          1 / k * G.zmodEvalDef s ζ E σ := by
  have h_step_23341 : auxDef_12646 := aux_lem_14218 aux_lem_28879 aux_lem_18630 aux_lem_10841 aux_lem_24360 aux_lem_26531 aux_lem_6395 aux_lem_31448 aux_lem_23184 aux_lem_15323 aux_lem_31844 aux_lem_11349 aux_lem_9196
  have hnum : auxDef_9982 := aux_lem_2141 aux_decl_994
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := aux_sym_8036
    exact le_trans (h_step_32633 l).1 (h_step_32633 l).2
  haveI : Nonempty (AuxNs4096.aux_sym_9450.aux_sym_384 dep) := by
    obtain ⟨l⟩ := aux_sym_8036
    exact ⟨⟨(l, 0), (h_step_32633 l).1⟩⟩
  have hb1 : 1 ≤ aux_sym_5 dep := Fintype.card_pos
  have h_step_2843 : aux_sym_5 dep ≤ b := by
    have h := Fintype.card_le_of_injective
      (fun β : AuxNs4096.aux_sym_9450.aux_sym_384 dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h_step_32633 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    exact h.trans hι
  have h_step_26621 : ∀ β : AuxNs4096.aux_sym_9450.aux_sym_384 dep, AuxNs4096.AuxNs5507.aux_sym_10603 dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (h_step_32633 β.1.1).2
  obtain ⟨hε0, aux_sym_3785, h_step_24931, h_step_52735⟩ := aux_decl_994.2 (aux_sym_5 dep) k hk
  obtain ⟨aux_sym_9176, -⟩ := aux_decl_994.1 (aux_sym_5 dep) hb1
  obtain ⟨-, hN, hAF, h_step_28090, h_step_119⟩ := hnum (aux_sym_5 dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ logSqrtDef_6 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k) := (hnum (aux_sym_5 dep) n k hb1 hn1 hk).1
  obtain ⟨hA, aux_sym_6589, par⟩ := aux_sym_5175 (AuxNs4096.aux_sym_9450.aux_sym_384 dep) (AuxNs4096.AuxNs5507.aux_sym_10603 dep) n
    (auxDef_11389 (aux_sym_5 dep) k) hε0 h_step_24931 hn1 h_step_26621
  have core := aux_lem_25578 G.aux_lem_25749 dep n k aux_sym_8036 h_step_32633 hk (aux_sym_10846 (aux_sym_5 dep)) (auxDef_11389 (aux_sym_5 dep) k) hε0 aux_sym_9176 (h_step_23341 dep) aux_sym_3785 h_step_24931 h_step_52735
    (logSqrtDef_6 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k)) (sqrtDef_23 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k))
    (auxDef_3513 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k)) (auxDef_11294 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k)) hA aux_sym_6589 par
  have hmono : (aux_decl_712 (aux_sym_5 dep) n k : ℝ) ≤ aux_decl_712 b n k := by
    exact_mod_cast aux_sym_2319 _ _ _ _ _ _ h_step_2843 le_rfl le_rfl
  refine ⟨⟨logSqrtDef_6 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k), auxDef_11389 (aux_sym_5 dep) k, hA, hε0⟩, hAF.trans hmono, aux_sym_3785, ?_, ?_, ?_⟩
  · show auxDef_11389 (aux_sym_5 dep) k / logSqrtDef_6 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (aux_decl_712 b n k : ℝ) * (auxDef_11389 (aux_sym_5 dep) k / logSqrtDef_6 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (h_step_119.trans hmono).trans hσ
    obtain ⟨hl, h_step_12206⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, h_step_12206⟩
    calc (1 : ℝ) ≤ aux_decl_712 (aux_sym_5 dep) n k * (auxDef_3513 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k) / 2) := h_step_28090
      _ ≤ aux_decl_712 b n k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

open AuxNs3967 in
theorem aux_lem_25762 : auxDef_12365 := by
  intro hL T b hT hτ hι
  have hk : 1 ≤ T.k := hT.card.2.2
  have h_step_54209 : T.k + 1 ≤ 20 * T.k ^ 4 := (aux_lem_30490 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_step_11817, hsN, h_step_29068, hs⟩ := zmod_prime_le_of_card_lem T.dep T.n b (20 * T.k ^ 4) hT.ne hT.dep hι (by omega)
  obtain ⟨-, aux_sym_9143, h_step_5902, hmN⟩ := aux_lem_30490 T.k (aux_sym_5792.aux_decl_712 b T.n (20 * T.k ^ 4)) (2 * T.k * aux_sym_5792.aux_decl_712 b T.n (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_step_29068
  intro J aux_sym_5952 M hM h_step_19980
  have hJ1 : ((AuxNs258.aux_sym_4564 T.n (2 * T.k * aux_sym_5792.aux_decl_712 b T.n (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := aux_sym_5952
  have h_step_35628 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have h_step_24035 : aux_sym_5167.aux_sym_17 M ≤ ((2 * T.k * aux_sym_5792.aux_decl_712 b T.n (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_step_19980.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_9143) h_step_35628)
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, hy⟩ := AuxNs258.aux_lem_31781 ⟨hT, hτ, aux_sym_9143, h_step_5902, h_step_11817, hsN, hmN⟩ h_step_35628
    (AuxNs258.aux_lem_9012 hL ⟨hT, hτ, aux_sym_9143, h_step_5902, h_step_11817, hsN, hmN⟩ le_rfl hJ1) M hM h_step_24035
  have h_step_15765 : 0 < J := aux_lem_14919 q J hq h_step_35628 aux_sym_5010
  refine ⟨q, hq, h_step_44009, aux_sym_5010, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_step_3452, h_step_9502, hU, h_step_52631, h_step_11501, hR⟩ := hy y e hV
  obtain ⟨h_step_47642, aux_sym_4271, hkp, h_step_42235⟩ :=
    aux_lem_21420 T.k (aux_sym_5792.aux_decl_712 b T.n (20 * T.k ^ 4)) (2 * T.k * aux_sym_5792.aux_decl_712 b T.n (20 * T.k ^ 4)) p s.N σ hk rfl h_step_29068 hsN h_step_52631 h_step_11501
  refine ⟨p, hp, s.N * σ, h_step_3452, hkp, h_step_47642, aux_sym_4271, fun y' hy' => ?_⟩
  obtain ⟨h_step_17229, h_step_38064⟩ := hs p W ζ σ E y' h_step_9502 hU h_step_42235 h_step_11501
  have h_step_47733 := hR y' hy'
  have aux_sym_4142 := aux_lem_3146 T _ J q y e hT h_step_15765 hV
  intro r hr
  obtain ⟨hS, hK, h_step_13535, h_step_29846, h_step_20840, hlen, aux_sym_7039⟩ := aux_sym_8188.aux_lem_27814 T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g ∧ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h_step_48525 := aux_sym_4142 r hr f hf
    have h2' := aux_sym_7039 f hf
    refine ⟨mul_nonneg h_step_48525.1 h2'.1, ?_⟩
    have := mul_le_mul h_step_48525.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨aux_sym_9176, hC⟩ := aux_lem_16589 r.pl (fun f => aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have h_step_1806 := aux_lem_18294 T.k (aux_sym_5792.aux_decl_712 b T.n (20 * T.k ^ 4)) (2 * T.k * aux_sym_5792.aux_decl_712 b T.n (20 * T.k ^ 4)) _ r.γ _ hk rfl h_step_17229 aux_sym_9176 hC h_step_29846 h_step_20840
  have h_step_23548 : 0 < G.zmodEvalDef s ζ E σ := by
    by_contra h
    push_neg at h
    have : (aux_sym_5792.aux_decl_712 b T.n (20 * T.k ^ 4) : ℝ) * G.zmodEvalDef s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_step_41470 : aux_decl_877 r.S = 1 := rfl
  have ht := aux_sym_8188.aux_lem_24819 r.pl (fun f => aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g)
    (fun f => AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' f.P))
    (fun f => AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => aux_sym_5167.aux_sym_8177 p T.dep (s.N * σ) y' r.S f.P)
    (fun f => aux_sym_5167.aux_sym_8177 p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' (r.K T.o)))
    (aux_sym_5167.aux_sym_8177 p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.zmodEvalDef s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * aux_sym_5792.aux_decl_712 b T.n (20 * T.k ^ 4) : ℕ) : ℝ)) h_step_23548 (by positivity) (fun f hf => (hc f hf).1)
    (h_step_38064 _ _ hS hK (by rw [h_step_41470]; omega))
    (fun f hf => ⟨h_step_38064 _ _ hS (aux_sym_7039 f hf).2.2.1 (by have := (aux_sym_7039 f hf).2.2.2.1; rw [h_step_41470]; omega),
      h_step_38064 _ _ hS (aux_sym_7039 f hf).2.2.2.2 (by rw [h_step_41470]; show 1 + 1 ≤ _; omega)⟩)
    (h_step_47733 r hr)
  exact ht.trans (add_le_add le_rfl h_step_1806)

end aux_sym_5167.aux_sym_6479
