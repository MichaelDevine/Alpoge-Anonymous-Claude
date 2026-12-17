import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14
import Proofs.General.AuxLemmas511
import Proofs.ZMod.ZmodNnrealFinset
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasureFilterDistLe2
import Proofs.Measure.MeasureFilterContinuousEq

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

namespace AuxNs4398

theorem zmod_lem_62 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have aux_sym_8036 : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 aux_sym_8036)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

end AuxNs4398

theorem aux_lem_18229 : auxDef_5072 := by
  intro h_step_49001 h_step_45265 h_step_14868 h_step_25942 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨h_step_5588, -, -, -, h_step_27642, -, -, -, -, -, -, -, -, -, -, -, -, h_step_19752, h_step_36607,
    -, -, -, -, h_step_30048, -, h_step_46275, -⟩ := aux_lem_24737
  have h_step_47896 : AuxNs96.zmodFinsetDef_26 := AuxNs96.aux_sym_8188.aux_sym_7357.aux_lem_4828 aux_lem_24737
  have aux_sym_1168 := h_step_45265 K dep τ hN hS
  have sl := h_step_14868 K dep τ hN hS
  have hπ : 0 < K.π := hN.aux_sym_10912.1
  let e₀ : AuxStruct196 dep × K.C ↪ aux_sym_6119 K dep × K.C :=
    Function.Embedding.inr.prodMap (Function.Embedding.refl _)
  have h_step_36678 : AuxNs6477 (R.Z ∘ e₀) (K.aux_decl_311 (aux_decl_53 K dep ∘ Sum.inr)) 0 :=
    h_step_5588 R.Z (K.aux_decl_311 (aux_decl_53 K dep)) 0 R.aux_sym_662 e₀
  have aux_sym_9871 := ((h_step_25942 K hN).2 (R.Z ∘ e₀) (aux_decl_53 K dep ∘ Sum.inr) h_step_36678 aux_sym_1168.card.2.2).1
    (fun α => (aux_sym_1168.size (.inr α)).2) 1 le_rfl
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : AuxStruct196 dep × K.C → auxDef_263 := fun β ω => aux_sym_387 (aux_sym_805 (aux_sym_3809 K dep τ u)) R.Z (aux_sym_363 K dep τ β.1, β.2) ω
  have h_step_6815 : aux_sym_10349 L (auxDef_1178 g R.F) (K.π / 4) :=
    h_step_30048 _ _ _ (h_step_27642 _ _ _ hoff fun (β : AuxStruct196 dep × K.C) v => v (aux_sym_363 K dep τ β.1, β.2))
  change K.S.AuxNs6603 1 _
  refine (h_step_49001 K.S).mono ((h_step_49001 K.S).ne q) le_rfl fun P hP h_step_8840 => ?_
  obtain ⟨E₀, h_step_35869⟩ := aux_sym_9871 P hP
  obtain ⟨E, hE, hind⟩ :=
    h_step_47896 _ (R.Z ∘ e₀) R.I R.I' E₀ _ (fun α => R.fld_2982 α.1 α.2) R.aux_sym_9193 h_step_35869
  have hq : IsUnit (((q : ℕ) : ZMod ((P.1 : ℕ) ^ n))) :=
    AuxNs4398.zmod_lem_62 h_step_8840 n
  let U : (ZMod ((P.1 : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : aux_sym_788 dep → (aux_sym_404 K dep → ℤ) → ℤ := fun β => (sl.fld_1544 u β).choose
  let Y : aux_sym_1256.aux_sym_1069.finsetDef_426 R.I → K.C → aux_sym_404 K dep → ℤ :=
    fun c I x => R.Z (.inl x, I) (aux_sym_383 R.I c)
  let w : AuxStruct196 dep × K.C → (ZMod ((P.1 : ℕ) ^ n))ˣ := fun α =>
    if α.1.2 then 1 else U ^ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 α.1.1)
  let s : aux_sym_1256.aux_sym_1069.finsetDef_426 R.I → AuxStruct196 dep × K.C → ZMod ((P.1 : ℕ) ^ n) := fun c α =>
    if α.1.2 then 0 else ((fs α.1.1 (Y c α.2) : ℤ) : ZMod ((P.1 : ℕ) ^ n))
  let e : aux_sym_1256.aux_sym_1069.finsetDef_426 R.I →
      (AuxStruct196 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) ≃ (AuxStruct196 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P.1 : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := aux_sym_1256.Indep.aux_sym_4519 hE.1 hind e
  let E₁ : AuxStruct196 dep × K.C → aux_sym_1797 → ZMod ((P.1 : ℕ) ^ n) := fun α ω =>
    e (aux_sym_1256.aux_sym_9859 R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (e₀ α) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨⟨β, b⟩, I⟩ := β
    cases b
    · have hl := (sl.fld_1544 u β).choose_spec (fun α => R.Z (α, I) ω)
      have hY : Y (aux_sym_1256.aux_sym_9859 R.I ω) I = (fun α => R.Z (α, I) ω) ∘ Sum.inl :=
        funext fun x => aux_sym_1256.aux_sym_1069.eq_of_finset_lem_437 (R.fld_878 x I) ω
      have hw : ((w ((β, false), I) : (ZMod ((P.1 : ℕ) ^ n))ˣ) : ZMod ((P.1 : ℕ) ^ n)) =
          ((u ^ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [w, U, u, Bool.false_eq_true, ite_false, Units.val_pow_eq_pow_val,
          IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (aux_sym_1256.aux_sym_9859 R.I ω) ((β, false), I) =
          ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, ite_false, hY]
      calc E₁ ((β, false), I) ω = s (aux_sym_1256.aux_sym_9859 R.I ω) ((β, false), I) +
            (w ((β, false), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, false), I) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) +
            ((u ^ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          rw [hs, hw, h ((β, false), I)]
          rfl
        _ = ((L ((β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          change _ = ((aux_sym_3809 K dep τ u (fun α => R.Z (α, I) ω) (aux_sym_363 K dep τ (β, false)) : ℤ) :
            ZMod ((P.1 : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ ((β, true), I) ω = s (aux_sym_1256.aux_sym_9859 R.I ω) ((β, true), I) +
            (w ((β, true), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, true), I) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          simp only [s, w, ite_true, Units.val_one, one_mul, zero_add, h ((β, true), I)]
          rfl
        _ = _ := rfl
  have h_step_20940 : zmodDef_125 ((P.1 : ℕ) ^ n) L E₁ ((1 : ℕ) * K.π) := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have h_step_26162 : zmodDef_125 ((P.1 : ℕ) ^ n) (auxDef_1178 g R.F) E₁ ((1 : ℕ) * K.π + K.π / 4) :=
    h_step_19752 _ _ _ E₁ _ (K.π / 4) h_step_20940 h_step_6815
  have hloc : ∀ β, Loc (auxDef_1178 g R.F β) := fun β => (R.aux_sym_662.1 (aux_sym_363 K dep τ β.1, β.2)).aux_decl_574 g
  have h_step_29921 := h_step_36607 _ (auxDef_1178 g R.F) E₁ _ h_step_26162 hloc g⁻¹
  have h_step_14939 : auxDef_1178 g⁻¹ (auxDef_1178 g R.F) = R.F := by
    funext β
    change aux_decl_574 (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [h_step_14939] at h_step_29921
  refine ⟨fun α => aux_decl_574 g⁻¹ (E₁ α), h_step_46275 _ _ _ _ _ h_step_29921 (by push_cast; linarith), ?_⟩
  have hfix : (fun ω α => aux_decl_574 g ((fun α => aux_decl_574 g⁻¹ (E₁ α)) α) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change aux_decl_574 (g * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [mul_inv_cancel]
    rfl
  rw [hfix]
  exact hI

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355

namespace AuxNs4707
variable {A : AuxStruct6} {q : Nat.Primes}
theorem le_of_dist_nnreal_lem_15 (midpoint : AuxNs286) {c : ℝ} (aux_sym_8248 : aux_decl_606 A c) {U T : A.M.F} {h : aux_sym_4202}
    {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.AuxNs1526 U) (aux_sym_5829 : aux_sym_10033.AuxNs2652 U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * aux_sym_2804 U.aux_sym_2728 ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2)
    (c₁ : A.B.aux_sym_139 q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.aux_sym_139 q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) :
    (A.aux_sym_68 q).b T ((A.aux_sym_68 q).aux_sym_344 (μ • U)) - ε * B - 2 * θ * B * aux_sym_2804 T.aux_sym_2728 ≤
      (A.aux_sym_68 q).b T ((A.aux_sym_68 q).aux_sym_344 ((2⁻¹ * μ) • (U ⊞₂ h • U))) := by
  have aux_sym_3759 : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * aux_sym_2804 U.aux_sym_2728 := mul_nonneg μ.2 (aux_sym_6881 _)
  have aux_sym_9577 : 0 ≤ B := s0.trans hB
  have aux_sym_864 : ∀ y z : A.M.F, (A.aux_sym_68 q).aux_sym_344 (h • y) = h • (A.aux_sym_68 q).aux_sym_344 y ∧
      (A.aux_sym_68 q).b (h • z) (h • (A.aux_sym_68 q).aux_sym_344 y) = (A.aux_sym_68 q).b z ((A.aux_sym_68 q).aux_sym_344 y) :=
          fun y z => A.aux_eq_lem_8588 q h y z _
  have norm : aux_sym_2804 (h • U).aux_sym_2728 = aux_sym_2804 U.aux_sym_2728 := by
    rw [← (A.aux_sym_68 q).dist_eq_lem_21, ← (A.aux_sym_68 q).dist_eq_lem_21, (aux_sym_864 U U).1,
        ← _root_.dist_smul h ((A.aux_sym_68 q).aux_sym_344 U),
      (A.aux_eq_lem_12039 q h AuxNs423.o).2]
  have cross : ∀ w Θ : A.M.F, A.AuxNs1526 w → A.AuxNs1526 Θ → aux_sym_10033.AuxNs2652 w R → aux_sym_10033.AuxNs2652 Θ R → aux_sym_2804 Θ.aux_sym_2728 =
      aux_sym_2804 U.aux_sym_2728 →
      A.B.aux_sym_139 q ((N : ℝ≥0) • w) Θ ≤ η → A.B.aux_sym_3621 q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 :=
          fun w Θ f f' l l' e hc => by
    refine (aux_sym_8248.cross q w Θ R N μ f f' l l' aux_sym_3759).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.aux_sym_68 q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.aux_sym_192 h) aux_sym_5829 (AuxNs2793.aux_lem_1490 aux_sym_5829 h) norm c₁)
    (cross (h • U) U (fin.aux_sym_192 h) fin (AuxNs2793.aux_lem_1490 aux_sym_5829 h) aux_sym_5829 rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + aux_sym_2804 (μ • U).aux_sym_2728 * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by
        ring, Real.sqrt_sq (by positivity), aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2))
        (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.toAuxStruct53.eq_of_nnreal_lem_290 h μ U).symm
  have aux_sym_10973 := (abs_le.1 (((A.aux_sym_68 q).dist_nnreal_eq_zero_lem T (h • T)).2.2.2.2 ((A.aux_sym_68 q).aux_sym_344 (μ • h • U)) AuxNs423.o
    ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem _ T).2.1 (A.aux_sym_68 q).aux_eq_zero_lem_1065)).1
  rw [(A.aux_sym_68 q).aux_eq_zero_lem_492, (A.aux_sym_68 q).aux_eq_zero_lem_492, (A.aux_sym_68 q).dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871, norm] at aux_sym_10973
  have aux_sym_1626 : (A.aux_sym_68 q).b (h • T) ((A.aux_sym_68 q).aux_sym_344 (μ • h • U)) =
      (A.aux_sym_68 q).b T ((A.aux_sym_68 q).aux_sym_344 (μ • U)) := by
    rw [swap, (aux_sym_864 (μ • U) T).1, (aux_sym_864 (μ • U) T).2]
  have prod := mul_le_mul ((aux_sym_6440.dist_le_lem_184 (L := A.M.Sub Unit) A.aux_sym_127 T (h • T)).trans hT) hB s0
      (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) aux_sym_9577
  have := mul_le_mul_of_nonneg_left err (aux_sym_6881 T.aux_sym_2728)
  rw [mul_smul, aux_sym_7451 μ]
  linarith
end AuxNs4707

theorem aux_lem_10618 : auxDef_8910 := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, aux_sym_1175⟩ := R.aux_sym_5050
  have all := (gram K dep τ hN hS).all
  have aux_sym_6713 : 0 ≤ aux_sym_1573 K.S (aux_decl_275 K dep τ) 0 := Real.sqrt_nonneg _
  generalize aux_sym_1573 K.S (aux_decl_275 K dep τ) 0 = g at aux_sym_1175 all aux_sym_6713
  have aux_sym_9284 := hN.aux_lt_lem_1298
  have aux_sym_1964 := hN.aux_sym_9855
  have h_step_11092 := hN.aux_lt_lem_457 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.aux_sym_9473
    rw [← hN.aux_eq_lem_1769]
    ring
  have aux_sym_3326 : 100 * K.aux_sym_5656 60 ≤ K.lam := (hN.aux_le_lem_760 (by norm_num)).trans_eq aux_sym_190.AuxNs2514.aux_eq_lem_16061
  have h_step_32707 : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left aux_sym_1964.le (hN.aux_le_lem_73 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * aux_sym_2804 (R.U l).aux_sym_2728 ≤
      m * (g / √2 ^ l + 2 * K.aux_sym_5656 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (aux_sym_1175 l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have aux_sym_517 : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.aux_sym_5656 29) ^ 2 := by
      rw [hB, hθ, aux_sym_190.AuxNs2514.aux_eq_lem_12762]
      field_simp
    have h₃ : 100 ≤ K.aux_sym_5656 29 := le_trans (by linarith [hN.aux_le_lem_8983 (i := 30) (by norm_num)])
      (hN.aux_le_lem_760 (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.aux_le_lem_2487 K.S.fld_2681.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.aux_sym_68 q).b T (R.aux_sym_283 q m) - l * (ε * B + 2 * θ * B * aux_sym_2804 T.aux_sym_2728) ≤
      (A.aux_sym_68 q).b T ((A.aux_sym_68 q).aux_sym_344 ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, AuxNs62.aux_sym_283]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * aux_sym_2804 (R.U l).aux_sym_2728 ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self aux_sym_6713 (root l).1]
      have step := AuxNs4707.le_of_dist_nnreal_lem_15 midpoint K.S.aux_sym_8186.twist (aux_sym_1175 l lt.le).1.1
          (aux_sym_1175 l lt.le).1.2.1 aux_sym_517
        (hθ ▸ (div_le_one (hN.aux_lt_lem_883 25)).2 (hN.aux_le_lem_73 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2
            (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.aux_sym_68 q).dist_le_lem_175 T ((A.aux_sym_68 q).aux_sym_344 ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.aux_sym_68 q).dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.aux_sym_5656 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have aux_sym_8380 := aux_sym_6881 T.aux_sym_2728
  have aux_sym_3336 : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have aux_sym_9577 : 0 ≤ B := hB ▸ by positivity
  have tot : (A.aux_sym_68 q).b T (R.aux_sym_283 q m) ≤ m *
      ((K.lam + 2 * K.aux_sym_5656 2) * aux_sym_2804 T.aux_sym_2728 + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left
        ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) aux_sym_8380
    have h₂ := mul_le_mul_of_nonneg_right aux_sym_3336 (show 0 ≤ ε * B + 2 * θ * B * aux_sym_2804 T.aux_sym_2728 by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * aux_sym_2804 T.aux_sym_2728) =
        m * (2 * K.aux_sym_5656 2 * aux_sym_2804 T.aux_sym_2728 + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, aux_sym_190.AuxNs2514.aux_eq_lem_12762]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have aux_sym_2765 : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.aux_sym_9445.1]
  have h_step_5330 := hN.aux_lt_lem_457 2
  have fst : K.L * (K.lam + 2 * K.aux_sym_5656 2) ≤ K.aux_sym_5656 11 * K.J := by
    have h₁ : K.L * K.lam = K.aux_sym_5656 13 * K.J := by rw [← aux_sym_190.AuxNs2514.aux_eq_lem_16061, aux_sym_190.AuxNs2514.aux_eq_lem_15160]
    have h₂ : K.L * K.aux_sym_5656 2 = K.aux_sym_5656 15 * K.J := aux_sym_190.AuxNs2514.aux_eq_lem_15160 2
    have h₃ := mul_le_mul_of_nonneg_right
        (hN.aux_le_lem_760 (i := 11) (j := 13) (by norm_num)) hN.aux_lt_lem_956.le
    have h₄ := mul_le_mul_of_nonneg_right
        (hN.aux_le_lem_760 (i := 11) (j := 15) (by norm_num)) hN.aux_lt_lem_956.le
    have h₅ := mul_pos (hN.aux_lt_lem_457 11) hN.aux_lt_lem_956
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.aux_sym_5656 2) * aux_sym_2804 T.aux_sym_2728 +
        (K.Q : ℝ) ^ 23 * K.lam * ε)) :=
        mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.aux_sym_5656 2) * aux_sym_2804 T.aux_sym_2728 + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right aux_sym_2765 (by positivity)
    _ = K.L * (K.lam + 2 * K.aux_sym_5656 2) * aux_sym_2804 T.aux_sym_2728 + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.aux_eq_lem_1769]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst aux_sym_8380) le_rfl

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.E (aux_sym_10349 auxDef_1178)

namespace AuxNs6804

theorem log_le_lem_302 {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have aux_sym_5417 : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left aux_sym_5417 hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

end AuxNs6804

theorem aux_lem_25941 : auxDef_8088 := by
  intro lattice aux_sym_6795 A n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, -⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.aux_sym_68 q).aux_sym_10069 (R.aux_sym_283 q m) = 0 := ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem _ 0).2.1
  have aux_sym_8248 := K.S.aux_sym_8186.twist
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := aux_sym_8248.box q (R.aux_sym_283 q m) y z K.S.aux_sym_4644 hvol K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := AuxNs6804.log_le_lem_302 K.S.aux_sym_8186.nonneg K.S.one_le
    have aux_sym_6613 := hK.aux_sym_9945
    simp only [AuxNs218.aux_sym_9945] at aux_sym_6613
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, h_step_55918⟩ := hg
    have aux_sym_5944 : auxDef_1178 g (R.Z ∘ Prod.map Sum.inl id) = R.Z ∘ Prod.map Sum.inl id :=
      funext fun x => aux_sym_1256.Renaming.eq_of_finset_lem_117 h_step_55918 hdisj.symm (R.fld_878 x.1 x.2)
    have h_step_1592 : aux_sym_10349 (auxDef_1178 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π := by
      rw [aux_sym_5944]
      have h0 : aux_sym_10349 (R.Z ∘ Prod.map Sum.inl id) (R.Z ∘ Prod.map Sum.inl id) 0 := by
        simp [aux_sym_10349, aux_sym_1256.aux_sym_297]
      exact h0.trans hK.aux_sym_10912.1.le
    have hd := hfix g h_step_1592
    have e1 := (aux_sym_8248.inv q g (g⁻¹ • R.aux_sym_283 q m)).2 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (aux_sym_8248.aux_sym_10973 q (g⁻¹ • R.aux_sym_283 q m) (R.aux_sym_283 q m) ((A.aux_eq_lem_12039 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.aux_sym_283 q m) (R.aux_sym_283 q m) = dist (g • R.aux_sym_283 q m) (R.aux_sym_283 q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have h_step_7959 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ aux_sym_2804 y.aux_sym_2728 := dist_nonneg
    have aux_sym_3326 : 0 ≤ K.aux_sym_5656 60 := (hK.aux_lt_lem_457 60).le
    have aux_sym_1236 : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
        simpa using hK.aux_le_lem_2126 (i := 0) (j := 13) (by norm_num)
      have hL := hK.aux_eq_lem_1769
      have hLp := hK.aux_sym_9473
      have h_step_21512 : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.aux_sym_9445.1]
    have aux_sym_5024 : Real.log ((q : ℕ) : ℝ) * (aux_sym_2804 y.aux_sym_2728 * dist (g⁻¹ • R.aux_sym_283 q m) (R.aux_sym_283 q m)) ≤
        K.aux_sym_5656 60 * K.J * aux_sym_2804 y.aux_sym_2728 := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (aux_sym_2804 y.aux_sym_2728 * dist (g • R.aux_sym_283 q m) (R.aux_sym_283 q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (aux_sym_2804 y.aux_sym_2728 * (m * (3 * K.aux_sym_5656 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) h_step_7959
        _ = K.aux_sym_5656 60 * aux_sym_2804 y.aux_sym_2728 * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.aux_sym_5656 60 * aux_sym_2804 y.aux_sym_2728 * K.J := mul_le_mul_of_nonneg_left aux_sym_1236 (mul_nonneg aux_sym_3326 hn)
        _ = K.aux_sym_5656 60 * K.J * aux_sym_2804 y.aux_sym_2728 := by ring
    rw [e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y ε hy hε hh
    have hb := aux_sym_6795 K dep τ hK hS R q m hG y ε hε fun l hl => hh ⟨l, hl⟩
    have hD := A.aux_sym_3481 hy.1
    simp only [AuxStruct6.logDef_120]
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

private theorem le_of_nnreal_lem_168 (hR : nnrealDef_206) (hG : nnrealDef_226) (hK' : nnrealCardSumDef_6) (h_step_26370 : AuxNs5326)
    (hB : AuxNs2765) (hD : distNnrealDef) {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : AuxNs97 K dep τ) (hK : K.Std)
    (hS : AuxNs38 K dep τ) (s t : aux_sym_788 dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.AuxNs1526 y ∧ K.AuxNs3690 y ∧ K.aux_sym_8586 a.F (K.aux_sym_6674 (AuxStruct196 dep)) (G.wt dep s t) y (K.aux_sym_5656 60) 100 1 ∧
      A.D y ≤ K.aux_decl_372 a.aux_sym_10777 (G.wt dep s t) + K.aux_sym_5656 60 * K.lam * K.J ∧ aux_sym_2804 y.aux_sym_2728 ≤ K.Q * K.lam ∧
      A.logDef_120 a.q a.Λ y ≤ 2 * K.aux_sym_5656 9 * K.lam * K.J := by
  have hN := hK.num
  have h_step_18731 := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).nnreal_fld_5 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.aux_lt_lem_1298]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.aux_le_lem_2126 (by norm_num)
  obtain ⟨y, h_step_10209, hrp, h_step_9743⟩ := hK' K hK a.F a.aux_sym_10777 (G.wt dep s t) a.aux_sym_662
    (fun α => (a.size α).1) h_step_18731.card.2.2 hsum
  have aux_sym_9871 : K.S.AuxStruct302 a.F ((10 : ℕ) * K.π) :=
    ((hB K hN).2 a.F a.aux_sym_10777 a.aux_sym_662 h_step_18731.card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
  have h_step_14260 := (hD K hN a.F (K.aux_sym_6674 (AuxStruct196 dep)) (G.wt dep s t) (G.wt dep s t) y y (K.aux_sym_5656 60) (K.aux_sym_5656 60)
    100 100 1 1 aux_sym_9871 hrp hrp (by norm_num) (by norm_num)
    (le_trans (by norm_num) (hN.aux_le_lem_7539 (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have h_step_33099 : K.aux_sym_8586 a.F (K.aux_sym_6674 (AuxStruct196 dep)) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.aux_sym_5656 50) 10
      (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (h_step_26370 K hN a.F (K.aux_sym_6674 (AuxStruct196 dep))).mono _ y _ _ _ _ _ _ hrp (hN.aux_le_lem_9100 (by norm_num))
      (by norm_num) (hN.aux_le_lem_971 10)
  have h_step_9445 := a.aux_sym_5421 1 s t y one_pos hst h_step_33099
  simp only [Nat.cast_one, one_mul] at h_step_9445
  have h_step_14821 : K.aux_sym_5656 60 ≤ K.lam := (hN.aux_le_lem_9100 (Nat.zero_le 60)).trans_eq aux_sym_190.AuxNs2514.aux_eq_lem_16061
  have aux_sym_6910 : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.aux_le_lem_3416, hN.aux_sym_9855]
  have h_step_15734 : K.aux_sym_5656 60 * K.lam * K.J ≤ K.aux_sym_5656 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.aux_le_lem_9100 (by norm_num)) hN.aux_sym_9855.le) hN.aux_lt_lem_956.le
  refine ⟨y, hrp.1.1, h_step_10209, hrp, h_step_9743, ?_, ?_⟩
  · have := (abs_le.1 h_step_14260).2
    linarith
  · unfold AuxStruct6.logDef_120
    linarith

theorem aux_lem_23877 : auxDef_10175 := by
  intro hR hG hK' h_step_26370 hB hD h_step_28517 hT A n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : aux_sym_788 dep → ℝ≥0, ∃ y : A.M.F, A.AuxNs1526 y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.AuxNs3690 y ∧ K.aux_sym_8586 a.F (K.aux_sym_6674 (AuxStruct196 dep)) (G.wt dep s t) y (K.aux_sym_5656 60) 100 1 ∧
      A.D y ≤ K.aux_decl_372 a.aux_sym_10777 (G.wt dep s t) + K.aux_sym_5656 60 * K.lam * K.J ∧ aux_sym_2804 y.aux_sym_2728 ≤ K.Q * K.lam ∧
      A.logDef_120 a.q a.Λ y ≤ 2 * K.aux_sym_5656 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := le_of_nnreal_lem_168 hR hG hK' h_step_26370 hB hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (h_step_28517 K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : aux_sym_788 dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧
      (l : ℝ) ≤ b * K.sig + 2 * K.aux_sym_5656 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.aux_sym_5656 4 * K.J) ≤ A.AuxNs3026 a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.aux_le_lem_8983 (i := 4) (by norm_num)
      linarith
  choose aux_sym_5807 h_step_21901 h_step_326 h_step_24405 using hl
  exact ⟨⟨x, aux_sym_5807, hxf, hxr, fun s t b => ⟨h_step_21901 s t b, h_step_326 s t b⟩, h_step_24405⟩⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end
