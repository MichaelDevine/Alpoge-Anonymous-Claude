import Proofs.General.AuxLemmas459
import Proofs.General.AuxLemmas652
import Proofs.General.Nnreal2
import Proofs.MvPolynomial.MvpolyLogNnrealLe2
import Proofs.MvPolynomial.MvpolyPrimeFinsetEq5
import Proofs.General.ExpLog
import Proofs.General.AuxLemmas433
import Proofs.General.AuxLemmas93

namespace aux_sym_5167.E.AuxStruct286
def auxDef_4038 (a k : ℕ) : ℕ := aux_sym_10695 a (2 * k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * k ^ 4))
def auxDef_10690 (k : ℕ) : ℕ := (auxDef_4038 (5 * k ^ 2) (aux_sym_10514.aux_sym_5464 k) + 1) * aux_sym_10514.aux_sym_5464 k
end aux_sym_5167.E.AuxStruct286

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 MvPolynomial
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

open aux_sym_5792 in
theorem zmod_prime_le_of_card_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (aux_sym_8036 : Nonempty ι)
    (h_step_32633 : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : AuxNs4096.AuxStruct286, s.A ≤ aux_decl_712 (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ aux_decl_712 (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (ζ : AuxNs5297 W n) (σ : ℝ)
      (E : G.AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      AuxNs4096.AuxNs124 ζ (σ ^ 2) → aux_sym_1256.AuxNs2909 (fun ω α => E α ω) → aux_decl_712 (a ^ 2) a k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ aux_decl_712 (a ^ 2) a k * G.zmodEvalDef s ζ E σ ∧ ∀ x x' : AuxNs4096.aux_sym_7815 (AuxNs4792 ι V), x.AuxNs366 (AuxNs4792.AuxNs149 k) →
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
  have h_step_2843 : aux_sym_5 dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : AuxNs4096.aux_sym_9450.aux_sym_384 dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h_step_32633 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc aux_sym_5 dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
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
  have hmono : (aux_decl_712 (aux_sym_5 dep) n k : ℝ) ≤ aux_decl_712 (a ^ 2) a k := by
    exact_mod_cast aux_sym_2319 _ _ _ _ _ _ h_step_2843 hn le_rfl
  refine ⟨⟨logSqrtDef_6 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k), auxDef_11389 (aux_sym_5 dep) k, hA, hε0⟩, hAF.trans hmono, aux_sym_3785, ?_, ?_, ?_⟩
  · show auxDef_11389 (aux_sym_5 dep) k / logSqrtDef_6 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (aux_decl_712 (a ^ 2) a k : ℝ) * (auxDef_11389 (aux_sym_5 dep) k / logSqrtDef_6 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (h_step_119.trans hmono).trans hσ
    obtain ⟨hl, h_step_12206⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, h_step_12206⟩
    calc (1 : ℝ) ≤ aux_decl_712 (aux_sym_5 dep) n k * (auxDef_3513 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k) / 2) := h_step_28090
      _ ≤ aux_decl_712 (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

theorem aux_le_lem_3064 (M : ℕ) {n n' : ℕ} (h : n ≤ n') : aux_sym_5477 M n ≤ aux_sym_5477 M n' := by
  unfold aux_sym_5477 aux_sym_4221 aux_sym_2422 aux_sym_3954 aux_sym_5687
  gcongr <;> norm_num

open AuxNs3967 in
theorem aux_lem_7783 (st : AuxNs5867) {T : AuxNs4834} {s : AuxNs4096.AuxStruct286} {m a : ℕ} {J : ℝ} (hH : AuxNs327 T s m)
    (hn : T.n ≤ a) (aux_sym_5952 : (aux_sym_10695 a m : ℝ) ≤ J) : zmodPrimeDef_3 T s m (aux_sym_10695 a m) J := by
  have hQ : 0 < 100 * m ^ 3 := lt_of_lt_of_le (by norm_num) (aux_le_lem_8539 hH).2.2.1
  have aux_sym_5336 : 1 ≤ aux_sym_5477 2000 a ^ 2 := Nat.one_le_pow _ _ (by unfold aux_sym_5477; omega)
  have mono : aux_sym_10695 T.n m ≤ aux_sym_10695 a m :=
    Nat.pow_le_pow_right hQ (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (aux_le_lem_3064 2000 hn) 2))
  have hF : zmodPrimeDef_9 T s m (aux_sym_10695 a m) J := aux_lem_8907 G.aux_sym_1987 aux_sym_8572 st hH
    (Nat.pow_le_pow_right hQ (by omega)) (le_trans (Nat.cast_le.2 mono) aux_sym_5952)
  have h_step_9421 := aux_sym_8188.aux_lem_27313 aux_sym_8188.aux_lem_24845
  have h_step_23767 := aux_lem_19554 h_step_9421 aux_lem_21708 aux_lem_1042 aux_lem_1814 aux_lem_25386 aux_lem_28000 aux_sym_8188.aux_lem_27814
  have hPl := aux_lem_14196 h_step_9421 h_step_23767 aux_lem_1814 aux_lem_1042 aux_lem_25386 aux_lem_28000 aux_sym_8188.aux_lem_27814 aux_sym_8188.aux_lem_18170
  have hR : sumDef_99 := aux_lem_11094 hPl aux_sym_8188.aux_lem_24845 aux_lem_1814 aux_lem_1042 aux_lem_25386 aux_sym_8188.aux_lem_10636 aux_sym_8188.aux_lem_17978 aux_lem_28000
    aux_sym_8188.aux_lem_27814 aux_sym_8188.aux_lem_18170
  have h_step_10213 : zmodPrimeDef_2 := aux_sym_8188.aux_lem_23769 aux_lem_33273 aux_sym_8572.aux_sym_4681 aux_lem_15011
  have h_step_35628 : 0 ≤ J := le_trans (Nat.cast_nonneg _) aux_sym_5952
  have hT := hH.wf
  intro M hM h_step_19980
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, h_step_31961⟩ := hF M hM h_step_19980
  have h_step_15765 : 0 < J := aux_lem_14919 q J hq h_step_35628 aux_sym_5010
  refine ⟨q, hq, h_step_44009, aux_sym_5010, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := h_step_31961 y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_step_3452, h_step_9502, hU, h_step_52631, h_step_11501, h_step_23599⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, h_step_3452, h_step_9502, hU, h_step_52631, h_step_11501, fun y' hy' => ?_⟩
  have h0 := aux_lem_24803 T _ J q y e p y' hT hV hy'
  have hrd := h_step_10213 T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (h_step_23599 y' hy')
  have aux_sym_4142 := aux_lem_3146 T _ J q y e hT h_step_15765 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have h_step_39066 := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, h_step_29846, h_step_20840, hlen, aux_sym_7039⟩ := aux_sym_8188.aux_lem_27814 T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g ∧ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h_step_48525 := aux_sym_4142 r hr f hf
    have h2' := aux_sym_7039 f hf
    refine ⟨mul_nonneg h_step_48525.1 h2'.1, ?_⟩
    have := mul_le_mul h_step_48525.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨aux_sym_9176, hC⟩ := aux_lem_16589 r.pl (fun f => aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, aux_sym_4352⟩ := hrd r hr
  have ht := aux_lem_30685 r.pl (fun f => aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g)
    (fun f => AuxStruct315.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => AuxStruct315.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' f.P))
    (fun f => AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (AuxStruct315.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 aux_sym_4352 h_step_39066
  have he := aux_decl_862 T.k m _ r.γ s.N hk hH.k hH.aux_sym_1412 aux_sym_9176 hC h_step_29846 h_step_20840
  exact ht.trans (add_le_add le_rfl he)

open AuxNs3967 in
theorem of_card_lem_26 (st : AuxNs5867) {T : AuxNs4834} {a : ℕ} (hT : T.AuxNs406) (hτ : ∀ l, T.τ l ≤ 1)
    (hι : Fintype.card T.ι ≤ a) (hn : T.n ≤ a) : primeDef_102 T (auxDef_4038 a T.k) (auxDef_4038 a T.k) := by
  have hk : 1 ≤ T.k := hT.card.2.2
  have h_step_54209 : T.k + 1 ≤ 20 * T.k ^ 4 := (aux_lem_30490 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_step_11817, hsN, h_step_29068, hs⟩ := zmod_prime_le_of_card_lem_2 T.dep T.n a (20 * T.k ^ 4) hT.ne hT.dep hι hn (by omega)
  obtain ⟨-, aux_sym_9143, h_step_5902, hmN⟩ := aux_lem_30490 T.k (aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_step_29068
  intro J aux_sym_5952 M hM h_step_19980
  have hJ1 : ((aux_sym_10695 a (2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := aux_sym_5952
  have h_step_35628 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have h_step_24035 : aux_sym_5167.aux_sym_17 M ≤ ((2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_step_19980.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_9143) h_step_35628)
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, hy⟩ := aux_lem_7783 st ⟨hT, hτ, aux_sym_9143, h_step_5902, h_step_11817, hsN, hmN⟩ hn hJ1 M hM h_step_24035
  have h_step_15765 : 0 < J := aux_lem_14919 q J hq h_step_35628 aux_sym_5010
  refine ⟨q, hq, h_step_44009, aux_sym_5010, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_step_3452, h_step_9502, hU, h_step_52631, h_step_11501, hR⟩ := hy y e hV
  obtain ⟨h_step_47642, aux_sym_4271, hkp, h_step_42235⟩ :=
    aux_lem_21420 T.k (aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl h_step_29068 hsN h_step_52631 h_step_11501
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
  have h_step_1806 := aux_lem_18294 T.k (aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl h_step_17229 aux_sym_9176 hC h_step_29846 h_step_20840
  have h_step_23548 : 0 < G.zmodEvalDef s ζ E σ := by
    by_contra h
    push_neg at h
    have : (aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4) : ℝ) * G.zmodEvalDef s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_step_41470 : aux_decl_877 r.S = 1 := rfl
  have ht := aux_sym_8188.aux_lem_24819 r.pl (fun f => aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g)
    (fun f => AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' f.P))
    (fun f => AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => aux_sym_5167.aux_sym_8177 p T.dep (s.N * σ) y' r.S f.P)
    (fun f => aux_sym_5167.aux_sym_8177 p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' (r.K T.o)))
    (aux_sym_5167.aux_sym_8177 p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.zmodEvalDef s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) h_step_23548 (by positivity) (fun f hf => (hc f hf).1)
    (h_step_38064 _ _ hS hK (by rw [h_step_41470]; omega))
    (fun f hf => ⟨h_step_38064 _ _ hS (aux_sym_7039 f hf).2.2.1 (by have := (aux_sym_7039 f hf).2.2.2.1; rw [h_step_41470]; omega),
      h_step_38064 _ _ hS (aux_sym_7039 f hf).2.2.2.2 (by rw [h_step_41470]; show 1 + 1 ≤ _; omega)⟩)
    (h_step_47733 r hr)
  exact ht.trans (add_le_add le_rfl h_step_1806)

open aux_sym_10514 AuxNs5223 in
theorem aux_lem_1057 (st : AuxNs5867) : cardDef_15 auxDef_10690 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J pl w g τ γ M aux_sym_5952 hτ aux_sym_7039 hM h_step_19980
  have aux_sym_6640 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := aux_lem_1944 aux_sym_7589 ι κ φ n s k hι hκ hφ hn hnk hs
  have h_step_44336 : 1 ≤ aux_sym_5464 k := le_trans aux_sym_6640 hk.le
  have h_step_15765 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_step_44336) aux_sym_5952
  obtain ⟨x, hA, hG, -⟩ := aux_lem_10575 ι φ s k hι hφ aux_sym_6640 hs g τ γ (fun j f => aux_sym_17 (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((aux_sym_7039 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_step_15765.le, by
      rw [div_le_iff₀ h_step_15765]; linarith [((aux_sym_7039 j hj).1 f).2.2.2]⟩, (aux_sym_7039 j hj).2.2.1, (aux_sym_7039 j hj).2.2.2⟩)
  have hM' : aux_sym_17 M ≤ ((listDef_82 ι κ φ n s k x).k : ℝ) * J :=
    h_step_19980.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_step_15765.le)
  have h_step_35628 : ((auxDef_4038 (5 * k ^ 2) (listDef_82 ι κ φ n s k x).k : ℕ) : ℝ) ≤ J := by
    refine le_trans ?_ aux_sym_5952
    exact_mod_cast (show auxDef_4038 (5 * k ^ 2) (aux_sym_5464 k) ≤ auxDef_10690 k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_step_44336))
  have card : Fintype.card (aux_sym_6157 ι κ φ s) ≤ 5 * k ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, aux_sym_3246⟩ := of_card_lem_26 st (hwf x) (aux_lem_2356 ι κ φ n s k x aux_sym_6640) card
    (show n ≤ 5 * k ^ 2 by nlinarith) J h_step_35628 M hM hM'
  refine ⟨q, hq, h_step_44009, aux_sym_5010, ?_⟩
  intro y e ρ h_step_25185 hρ h_step_16510
  obtain ⟨p, hp, N, h_step_3452, hkp, h_step_47642, aux_sym_4271, h_step_52211⟩ := aux_sym_3246 _ _
    (aux_lem_29615 aux_lem_5042 aux_sym_7589 ι κ φ n s k hι hκ hφ hn hnk hs (auxDef_4038 (5 * k ^ 2) (aux_sym_5464 k)) J pl w g τ γ M q y e ρ x aux_sym_5952 hτ
      (fun j hj => ⟨(aux_sym_7039 j hj).1, (aux_sym_7039 j hj).2.1⟩) h_step_44009 h_step_25185 (fun i => (hρ i).1) h_step_16510 hA)
  refine ⟨p, hp, h_step_3452, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => h_step_3452 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, aux_sym_2075⟩ := aux_lem_13787 ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) h_step_16510 hz
  exact aux_lem_2712 aux_sym_173 aux_lem_8818 aux_lem_2402 aux_decl_363 (aux_lem_31437 aux_lem_2402 aux_sym_7589 aux_lem_32573 aux_lem_1880 aux_lem_16457 aux_lem_26961 aux_lem_18418) aux_sym_6475 aux_sym_7589 ι κ φ n s k hι hκ hφ hn hnk hs z ρ (fun j f => X (pl j f)) g τ γ x p N
    (aux_sym_5721 (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => aux_sym_17 (mvpolyDef_204 (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => aux_sym_17 (w i f) / J)
    (fun c => ⟨(hρ c).1.1, aux_sym_2075 c⟩) (fun j _ f => by rw [totalDegree_X]; exact aux_sym_6640) hkp h_step_47642 aux_sym_4271
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (h_step_52211 _ hrep) hA

end aux_sym_5167.E.AuxStruct286
