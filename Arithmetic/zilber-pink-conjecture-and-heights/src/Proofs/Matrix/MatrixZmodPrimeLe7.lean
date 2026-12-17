module

public import Proofs.ZMod.ZmodPrimeNnreal47
public import Proofs.Metric.ZmodPrimeDistLe23
public import Proofs.ZMod.ZmodPrimeFinsetLe2
public import Proofs.Measure.MeasureZmodPrimeLe78
public import Proofs.ZMod.ZmodPrimeNnreal45
public import Proofs.Measure.MeasureMatrixRingHom5
public import Proofs.Measure.MeasurableMeasureIntegrableLe82

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D)
  {n : ℕ} {T aux_sym_1872 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))


private theorem aux_le_lem_8543 {k aux_sym_1872 T φ aux_sym_4818 aux_sym_2733 nu aux_sym_9512 lo : ℝ} (hk : 3 ≤ k) (aux_sym_6184 : 0 ≤ aux_sym_1872) (hT : 1 ≤ T) (hφ : 0 ≤ φ)
    (h_step_44293 : aux_sym_4818 ≤ 4 * aux_sym_1872 * T * φ) (h_step_10436 : 0 ≤ aux_sym_2733) (h_step_16038 : aux_sym_2733 ≤ aux_sym_1872 * T) (h_step_53406 : 0 ≤ nu)
    (h_step_13830 : nu ≤ 2 * aux_sym_1872 * T) (h_step_54627 : 0 ≤ lo) (hlo : lo ≤ aux_sym_1872) (h_step_8519 : 0 ≤ aux_sym_9512) (hH : aux_sym_9512 ≤ T ^ 2) :
    (k * aux_sym_4818) * (k * (2 * aux_sym_2733)) + ((k + 1) * aux_sym_4818) * ((k + 1) * (2 * (aux_sym_2733 + nu))) + lo ^ 2 * aux_sym_9512 + 20 * aux_sym_1872 ^ 2 * T ≤
      10 ^ 4 * aux_sym_1872 ^ 2 * T ^ 4 * (1 + k ^ 2 * φ) := by
  have aux_sym_6142 : 0 ≤ k := by linarith
  have aux_sym_4786 : 0 ≤ T := by linarith
  have aux_sym_10464 : T ≤ T ^ 2 := by nlinarith
  have h_step_40314 : T ^ 2 ≤ T ^ 4 := by nlinarith
  have e1 : (k * aux_sym_4818) * (k * (2 * aux_sym_2733)) ≤ (k * (4 * aux_sym_1872 * T * φ)) * (k * (2 * (aux_sym_1872 * T))) := by gcongr
  have e2 : ((k + 1) * aux_sym_4818) * ((k + 1) * (2 * (aux_sym_2733 + nu))) ≤
      ((k + 1) * (4 * aux_sym_1872 * T * φ)) * ((k + 1) * (2 * (aux_sym_1872 * T + 2 * aux_sym_1872 * T))) := by gcongr
  have aux_sym_7858 : lo ^ 2 * aux_sym_9512 ≤ aux_sym_1872 ^ 2 * T ^ 2 := by gcongr
  have aux_sym_6640 : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
  have hB : 0 ≤ aux_sym_1872 ^ 2 * T ^ 2 * φ := by positivity
  have aux_sym_755 : ((k + 1) * (4 * aux_sym_1872 * T * φ)) * ((k + 1) * (2 * (aux_sym_1872 * T + 2 * aux_sym_1872 * T))) =
      24 * (k + 1) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ) := by ring
  have aux_sym_6595 : (k * (4 * aux_sym_1872 * T * φ)) * (k * (2 * (aux_sym_1872 * T))) = 8 * k ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ) := by ring
  have aux_sym_8197 : 24 * (k + 1) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ) ≤ 96 * k ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ) := by nlinarith
  have h_step_33036 : aux_sym_1872 ^ 2 * T ^ 2 * φ ≤ aux_sym_1872 ^ 2 * T ^ 4 * φ := by
    have : aux_sym_1872 ^ 2 * φ * T ^ 2 ≤ aux_sym_1872 ^ 2 * φ * T ^ 4 := mul_le_mul_of_nonneg_left h_step_40314 (by positivity)
    linarith
  have aux_sym_8291 : aux_sym_1872 ^ 2 * T ≤ aux_sym_1872 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left (aux_sym_10464.trans h_step_40314) (by positivity)
  have aux_sym_1340 : aux_sym_1872 ^ 2 * T ^ 2 ≤ aux_sym_1872 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left h_step_40314 (by positivity)
  have aux_sym_969 : 0 ≤ k ^ 2 := by positivity
  have aux_sym_10327 : k ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ) ≤ k ^ 2 * (aux_sym_1872 ^ 2 * T ^ 4 * φ) := mul_le_mul_of_nonneg_left h_step_33036 aux_sym_969
  nlinarith

private theorem log_le_lem_513 {p n M c₀ q : ℕ} [Fact p.Prime] [NeZero M] {T : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log p ≤ T) (hc₀ : (c₀ : ℝ) ≤ T) (hM : (M : ℝ) ≤ Real.exp T) (hq : (q : ℝ) ≤ Real.exp T) :
    Real.log ((p ^ n * (M * ((p ^ n) ^ c₀ * q)) : ℕ) : ℝ) ≤ (2 * T) ^ 2 := by
  have aux_sym_4786 : 0 ≤ T := by linarith
  have h_step_39531 : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp T → Real.log y ≤ T := fun y hy h => by
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact aux_sym_4786
    · exact (Real.log_le_iff_le_exp h0).2 h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have aux_sym_7333 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h_step_5770 := h_step_39531 M aux_sym_7333.le hM
  have hlq := h_step_39531 _ (Nat.cast_nonneg _) hq
  have h_step_45122 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have h_step_56121 : 0 ≤ (n : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) h_step_45122
  have aux_sym_10464 : T ≤ T ^ 2 := le_self_pow₀ hT two_ne_zero
  have hc : (c₀ : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul hc₀ hn h_step_56121 aux_sym_4786
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · subst h0; simp only [mul_zero, Nat.cast_zero, Real.log_zero]; positivity
  · have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast h0
    push_cast
    rw [Real.log_mul (pow_pos hp0     _).ne' (mul_pos aux_sym_7333 (mul_pos (pow_pos (pow_pos hp0 _) _) aux_sym_2439)).ne',
      Real.log_mul aux_sym_7333.ne' (mul_pos (pow_pos (pow_pos hp0 _) _) aux_sym_2439).ne',
      Real.log_mul (pow_pos (pow_pos  hp0 _) _).ne' aux_sym_2439.ne']
    simp only [Real.log_pow]
    linarith only [hc, h_step_5770, hlq, hn, aux_sym_10464, hT]

open Classical in
theorem of_zmod_exp_lem_3 (hW : auxDef_5356) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, AuxNs5949 n (b α)) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (h_step_45899 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (aux_sym_3898 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ aux_sym_1872)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_step_13612 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [Fintype h_step_39495] (X : aux_sym_1797 → ZMod M) (T₀ : aux_sym_1797 → h_step_41925) (T₁ : aux_sym_1797 → h_step_39495)
    (h_step_1663 : AuxNs2909 fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (h_step_44881 : (Fintype.card h_step_41925 : ℝ) ≤ Real.exp T) (h_step_49748 : (Fintype.card h_step_39495 : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ℤ) (hV : V none = aux_sym_1850 X)
    (h_step_47763 : ∀ a, Loc (V (some (.inl a))) ∧ auxDef_10189 (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ auxDef_10189 (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod (p ^ n)) (hE : AuxNs1163 τ E V)
    (v' : ℤ) (hv' : ((v' : ZMod p) : OnePoint (ZMod p)) ∉ N)
    (h_step_3873 : aux_sym_297 (fun ω => aux_sym_1850 (aux_sym_76 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ aux_sym_1850 X ω + v' * V (some (.inr j)) ω) ≤ τ) :
    let x := zmodNnrealDef_33 S n b E none (some (.inr j))
    ∀ r, aux_sym_2804 (aux_sym_312 p N (auxDef_1360 x) r) ^ 2 + 2 * N.card * lo * (Cone.aux_sym_127 p n (b none) +
        primeNnrealSumDef p n (fun a : σ₀ => b (some (.inl a)))) - cardDef_67 aux_sym_1872 T τ (Fintype.card (Option (σ₀ ⊕ σ₁))) N.card ≤
      aux_sym_2804 (aux_sym_312 p (insert ((v' : ZMod p) : OnePoint (ZMod p)) N)
        (Function.update (auxDef_1360 x) ((v' : ZMod p) : OnePoint (ZMod p))
          (lo.toNNReal • aux_sym_9505 W fun ω => (aux_sym_76 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) r) ^ 2 := by
  intro x r
  classical
  obtain ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, h_step_16104, h_step_21673, h_step_15820, aux_sym_9862, aux_sym_4717, -, -, hf1, hf2⟩ :=
    zmod_card_le_lem_9 j X T₀ T₁ h_step_1663 V hV h_step_47763 hV₁ E hE v' h_step_3873
  set v : OnePoint (ZMod p) := ((v' : ZMod p) : OnePoint (ZMod p)) with h_step_46596
  set L : aux_sym_1797 → ZMod (p ^ n) := fun ω => E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω with hL
  set Z' := fun ω => (Z₂ ω, (fun a => E'' (some (.inl a)) ω), Z₀ ω) with hZ'
  have aux_sym_8036 : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := (Option.some_ne_none _).symm
  have h_step_54789 : v ∉ N := hv'
  have hF : aux_sym_9833.Cone.AuxNs6901 (E'' none) (E'' (some (.inr j))) v L (E'' (some (.inr j))) := by
    refine ⟨!![1, (v' : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [aux_sym_378, Fin.sum_univ_two, L]
    · funext ω; simp [aux_sym_378, Fin.sum_univ_two]
    · rcases n with _ | n'
      · have hs : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        rw [Subsingleton.elim (L ω) (aux_sym_4010 (E'' none) (E'' (some (.inr j))) v ω), Units.val_one, one_mul]
      · rw [zmod_eq_lem_209, zmod_eq_lem_209, Units.val_one, one_mul]
        simp [L, aux_sym_4010, v, map_add, map_mul, map_intCast, ZMod.natCast_val]
  have h_step_41798 : Indep L Z' := by
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × h_step_41925) × ((σ₁ → ZMod (p ^ n)) × h_step_39495)) ≃
        (ZMod (p ^ n) × ((ZMod M × (σ₀ → ZMod (p ^ n)) × h_step_41925) × (σ₁ → ZMod (p ^ n)) × h_step_39495)) :=
      { toFun := fun w => (w.1.1, (w.1.2, w.2.1.1, w.2.1.2), w.2.2.1, w.2.2.2)
        invFun := fun w => ((w.1, w.2.1.1), (w.2.1.2.1, w.2.1.2.2), (w.2.2.1, w.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := aux_sym_1069.aux_lem_17925 aux_sym_9862 e
    have h2 : AuxNs2909 (aux_sym_352 L fun ω => (Z' ω, (fun b' => E'' (some (.inr b')) ω), Z₁ ω)) := h1
    exact (aux_sym_3104.1 h2).2.2.mono (aux_sym_1069.aux_lem_22342 _) fun ω ω' h => congrArg Prod.fst h
  have hA : ∀ α ∈ (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))),
      ∃ (Δ : Type) (h_step_26764 : aux_sym_1797 → Δ), Indep (E'' α) h_step_26764 ∧ auxDef_10189 (aux_sym_352 L Z') (aux_sym_352 (E'' α) h_step_26764) ∧
        auxDef_10189 (aux_sym_352 (E'' α) h_step_26764) (aux_sym_352 L Z') := by
    intro α hα
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hα
    let sp := Equiv.piSplitAt a fun _ : σ₀ => ZMod (p ^ n)
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × h_step_41925) × ((σ₁ → ZMod (p ^ n)) × h_step_39495)) ≃
        (ZMod (p ^ n) × (ZMod (p ^ n) × ZMod M × h_step_41925 × ({a' // a' ≠ a} → ZMod (p ^ n))) ×
          ((σ₁ → ZMod (p ^ n)) × h_step_39495)) :=
      { toFun := fun w => ((sp w.2.1.1).1, (w.1.1, w.1.2, w.2.1.2, (sp w.2.1.1).2), w.2.2)
        invFun := fun y => ((y.2.1.1, y.2.1.2.1), (sp.symm (y.1, y.2.1.2.2.2), y.2.1.2.2.1), y.2.2)
        left_inv := fun w => by simp
        right_inv := fun y => by simp }
    have h1 := aux_sym_1069.aux_lem_17925 aux_sym_9862 e
    refine ⟨_, fun ω => (L ω, Z₂ ω, Z₀ ω, fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω), ?_, ?_, ?_⟩
    · have h2 : AuxNs2909 (aux_sym_352 (E'' (some (.inl a))) fun ω =>
          ((L ω, Z₂ ω, Z₀ ω, fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω),
            (fun b' => E'' (some (.inr b')) ω), Z₁ ω)) := h1
      exact (aux_sym_3104.1 h2).2.2.mono (aux_sym_1069.aux_lem_22342 _) fun ω ω' h => congrArg Prod.fst h
    · intro ω ω' h
      have h0 : E'' (some (.inl a)) ω = E'' (some (.inl a)) ω' := congrArg Prod.fst h
      have hL' : L ω = L ω' := congrArg (fun q => q.2.1) h
      have hz2 : Z₂ ω = Z₂ ω' := congrArg (fun q => q.2.2.1) h
      have h_step_18726 : Z₀ ω = Z₀ ω' := congrArg (fun q => q.2.2.2.1) h
      have h4 : (fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω) = fun a' => E'' (some (.inl a'.1)) ω' :=
        congrArg (fun q => q.2.2.2.2) h
      refine Prod.ext hL' (Prod.ext hz2 (Prod.ext (funext fun a' => ?_) h_step_18726))
      by_cases ha : a' = a
      · subst ha; exact h0
      · exact congrFun h4 ⟨a', ha⟩
    · intro ω ω' h
      have hL' : L ω = L ω' := congrArg Prod.fst h
      have hz2 : Z₂ ω = Z₂ ω' := congrArg (fun q => q.2.1) h
      have h_step_4308 : (fun a => E'' (some (.inl a)) ω) = fun a => E'' (some (.inl a)) ω' :=
        congrArg (fun q => q.2.2.1) h
      have h_step_18726 : Z₀ ω = Z₀ ω' := congrArg (fun q => q.2.2.2) h
      exact Prod.ext (congrFun h_step_4308 a) (Prod.ext hL' (Prod.ext hz2 (Prod.ext h_step_18726 (funext fun a' => congrFun h_step_4308 a'.1))))
  have h_step_49974 := finset_card_le_of_zmod_lem_3 S none (some (.inr j)) b N hW aux_sym_8036 hb
    (fun m μ _ => hint m μ) (fun m μ _ => by
      by_cases hd : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
      · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 hd))
      · exact Or.inr (aux_sym_3898 m μ hd).2) h_step_45899 hk E'' h_step_15820 h_step_54789 hF h_step_41798
    (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))) (by simp) (by simp) hA lo.toNNReal r
  set c : ℕ := Fintype.card (Option (σ₀ ⊕ σ₁)) with hc
  set x'' := zmodNnrealDef_33 S n b E'' none (some (.inr j)) with hx''
  have h_step_19939 : 0 ≤ aux_sym_1872 := le_trans (NNReal.coe_nonneg _) (aux_sym_6184 none 0 0)
  have aux_sym_4786 : 0 ≤ T := by linarith
  have h_step_45122 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have h_step_56121 : 0 ≤ (n : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) h_step_45122
  have h_step_16986 : ((aux_sym_1872.toNNReal : ℝ≥0) : ℝ) = aux_sym_1872 := Real.coe_toNNReal _ h_step_19939
  have h_step_2350 : ∀ α, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, b α 0 μ ≤ aux_sym_1872.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, h_step_16986]; exact aux_sym_6184 α 0 μ
  have hε0 : (0 : ℝ) ≤ 8 * c * τ := by positivity
  set aux_sym_4818 : ℝ := 4 * (aux_sym_1872.toNNReal : ℝ) * (√(c : ℝ) * aux_sym_2300 (8 * c * τ) (n * Real.log p)) with h_step_44293
  set aux_sym_2733 : ℝ := (aux_sym_1872.toNNReal : ℝ) * √((c : ℝ) * n * Real.log p) with h_step_16038
  have h_step_5654 : 0 ≤ aux_sym_4818 := by rw [h_step_44293, aux_sym_2300]; positivity
  have h_step_10436 : 0 ≤ aux_sym_2733 := by rw [h_step_16038]; positivity
  have hdist : ∀ w, dist (auxDef_1360 x w) (auxDef_1360 x'' w) ≤ aux_sym_4818 := by
    intro w
    rcases w with _ | s
    · show dist (0 : W.M.F) 0 ≤ aux_sym_4818
      simpa using h_step_5654
    · exact dist_log_le_of_zmod_lem_4 S b hb h_step_2350 aux_sym_8036 hE.1 h_step_15820 hε0 h_step_13612 aux_sym_4717 (s.val : ℤ)
  have h_step_14260 : ∀ {F : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod (p ^ n)}, (AuxNs2909 fun ω α => F α ω) →
      ∀ w, aux_sym_2804 (auxDef_1360 (zmodNnrealDef_33 S n b F none (some (.inr j))) w) ≤ aux_sym_2733 := by
    intro F hF w
    rcases w with _ | s
    · show aux_sym_2804 (0 : W.M.F) ≤ aux_sym_2733
      simpa [aux_sym_2804] using h_step_10436
    · exact aux_sym_9833.Cone.log_card_le_of_nnreal_lem_3 S hb h_step_2350 (of_zmod_lem_68 aux_sym_8036 hF _)
  have hsum : ∀ (s : Finset (OnePoint (ZMod p))) (f : OnePoint (ZMod p) → ℝ) (B : ℝ), (∀ w, f w ≤ B) →
      ∑ w ∈ s, f w ≤ s.card * B := fun s f B h => by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul s f B fun w _ => h w
  have h1 : aux_sym_2804 (aux_sym_312 p N (auxDef_1360 x) r) ^ 2 ≤
      aux_sym_2804 (aux_sym_312 p N (auxDef_1360 x'') r) ^ 2 + ((N.card : ℝ) * aux_sym_4818) * ((N.card : ℝ) * (2 * aux_sym_2733)) := by
    have e := dist_sum_le_of_zmod_lem_4 N (auxDef_1360 x) (auxDef_1360 x'') r
    have s1 := hsum N _ aux_sym_4818 hdist
    have s2 := hsum N (fun w => aux_sym_2804 (auxDef_1360 x w) + aux_sym_2804 (auxDef_1360 x'' w)) (2 * aux_sym_2733) fun w => by
      have := h_step_14260 hE.1 w; have := h_step_14260 h_step_15820 w; linarith
    have aux_sym_7098 : (∑ w ∈ N, dist (auxDef_1360 x w) (auxDef_1360 x'' w)) * ∑ w ∈ N, (aux_sym_2804 (auxDef_1360 x w) + aux_sym_2804 (auxDef_1360 x'' w))
        ≤ ((N.card : ℝ) * aux_sym_4818) * ((N.card : ℝ) * (2 * aux_sym_2733)) :=
      mul_le_mul s1 s2 (Finset.sum_nonneg fun w _ => add_nonneg dist_nonneg dist_nonneg) (by positivity)
    linarith
  set u : W.M.F := lo.toNNReal • aux_sym_9505 W (aux_sym_352 L Z') with hu
  have h2 : aux_sym_2804 (aux_sym_312 p (insert v N) (Function.update (auxDef_1360 x'') v u) r) ^ 2 ≤
      aux_sym_2804 (aux_sym_312 p (insert v N) (Function.update (auxDef_1360 x) v u) r) ^ 2 +
        (((N.card : ℝ) + 1) * aux_sym_4818) * (((N.card : ℝ) + 1) * (2 * (aux_sym_2733 + aux_sym_2804 u))) := by
    have e := dist_sum_le_of_zmod_lem_4 (insert v N) (Function.update (auxDef_1360 x'') v u)
      (Function.update (auxDef_1360 x) v u) r
    have hcard : ((insert v N).card : ℝ) = N.card + 1 := by
      rw [Finset.card_insert_of_notMem h_step_54789]; push_cast; ring
    have hu0 : 0 ≤ aux_sym_2804 u := dist_nonneg
    have s1 := hsum (insert v N) (fun w => dist (Function.update (auxDef_1360 x'') v u w)
      (Function.update (auxDef_1360 x) v u w)) aux_sym_4818 fun w => by
        by_cases hw : w = v
        · subst hw; simp [h_step_5654]
        · simp only [Function.update_of_ne hw]; rw [dist_comm]; exact hdist w
    have s2 := hsum (insert v N) (fun w => aux_sym_2804 (Function.update (auxDef_1360 x'') v u w) +
      aux_sym_2804 (Function.update (auxDef_1360 x) v u w)) (2 * (aux_sym_2733 + aux_sym_2804 u)) fun w => by
        by_cases hw : w = v
        · subst hw; simp only [Function.update_self]; linarith
        · simp only [Function.update_of_ne hw]; have := h_step_14260 hE.1 w; have := h_step_14260 h_step_15820 w; linarith
    rw [hcard] at s1 s2
    have aux_sym_7098 := mul_le_mul s1 s2 (Finset.sum_nonneg fun w _ => add_nonneg dist_nonneg dist_nonneg) (by positivity)
    linarith
  have h_step_9377 : Loc X := by
    have := h_step_1663.1.comp fun q : ZMod M × h_step_41925 × h_step_39495 => q.1
    exact this
  have h_step_2145 : Loc T₀ := h_step_1663.1.comp fun q : ZMod M × h_step_41925 × h_step_39495 => q.2.1
  have h_step_26200 : Loc (aux_sym_352 (aux_sym_76 X fun ω => v' * V (some (.inr j)) ω) T₀) := by
    have hl := (Loc.aux_sym_352 (Loc.aux_sym_352 h_step_9377 (hV₁ j).1) h_step_2145).comp
      fun q : (ZMod M × ℤ) × h_step_41925 => (q.1.1 + ((v' * q.1.2 : ℤ) : ZMod M), q.2)
    convert hl using 1
    funext ω
    simp [aux_sym_352, aux_sym_76, Function.comp]
  set aux_sym_924 := fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω) with h_step_2853
  have h_step_33797 : AuxNs2909 (fun ω => (R₂ ω, R₀ ω)) := by
    have h := aux_sym_1069.aux_lem_17925 h_step_16104 (Equiv.prodAssoc _ _ _).symm
    exact (aux_sym_3104.1 (show AuxNs2909 (aux_sym_352 (fun ω => (R₂ ω, R₀ ω)) R₁) from h)).1
  have h_step_51390 : Indep aux_sym_924 (fun ω => (R₂ ω, R₀ ω)) := h_step_21673.mono (aux_sym_1069.aux_lem_22342 _) fun ω ω' h => by
    have a1 : R₂ ω = R₂ ω' := congrArg Prod.fst h
    have a2 : R₀ ω = R₀ ω' := congrArg (fun q => q.2.1) h
    exact Prod.ext a1 a2
  have h_step_26938 : auxDef_10189 (fun ω α => E α ω) aux_sym_924 := fun ω ω' h => congrArg Prod.fst h
  have h_step_37116 : auxDef_10189 (aux_sym_352 (aux_sym_76 X fun ω => v' * V (some (.inr j)) ω) T₀) aux_sym_924 := by
    intro ω ω' h
    have hX : X ω = X ω' := congrArg (fun q => q.2.1) h
    have h0 : T₀ ω = T₀ ω' := congrArg (fun q => q.2.2.1) h
    have h1 : T₁ ω = T₁ ω' := congrArg (fun q => q.2.2.2) h
    have h_step_1482 : V (some (.inr j)) ω = V (some (.inr j)) ω' := (hV₁ j).2 ω ω' h1
    simp only [aux_sym_352, aux_sym_76, hX, h0, h_step_1482]
  have h_step_39879 : aux_sym_9505 W (aux_sym_352 L Z') = aux_sym_9505 W (aux_sym_352 (aux_sym_352 (aux_sym_76 X fun ω => v' * V (some (.inr j)) ω) T₀)
      (fun ω => (R₂ ω, R₀ ω))) := by
    refine AuxNs4172.aux_eq_lem_2849 (fun ω ω' h => hf1 ω ω' ?_) (fun ω ω' h => ?_)
    · have a1 := congrArg (fun q => q.1.1) h
      have a2 := congrArg (fun q => q.1.2) h
      have a3 := congrArg (fun q => q.2.1) h
      have aux_sym_6438 := congrArg (fun q => q.2.2) h
      exact Prod.ext a1 (Prod.ext a3 (Prod.ext a2 aux_sym_6438))
    · have e := hf2 ω ω' h
      have a1 := congrArg (fun q => q.1) e
      have a2 := congrArg (fun q => q.2.1) e
      have a3 := congrArg (fun q => q.2.2.1) e
      have aux_sym_6438 := congrArg (fun q => q.2.2.2) e
      exact Prod.ext (Prod.ext a1 a3) (Prod.ext a2 aux_sym_6438)
  have hcomp : aux_sym_2804 (aux_sym_312 p (insert v N) (Function.update (auxDef_1360 x) v u) r) ^ 2 =
      aux_sym_2804 (aux_sym_312 p (insert v N) (Function.update (auxDef_1360 x) v
        (lo.toNNReal • aux_sym_9505 W fun ω => (aux_sym_76 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) r) ^ 2 +
        ((lo.toNNReal : ℝ≥0) : ℝ) ^ 2 * H (fun ω => (R₂ ω, R₀ ω)) := by
    rw [hu, h_step_39879]
    exact AuxNs4172.of_zmod_nnreal_lem_20 S j b N h_step_54789 hb hE.1 h_step_26200 h_step_33797 h_step_51390 h_step_26938 h_step_37116 lo.toNNReal r
  have ht : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hlo.le
  have h_step_9040 := AuxNs4172.finset_card_le_of_log_lem_5 (N := N) (hb none) (hb (some (.inr j))) hT hn (aux_sym_6184 none) hint hk
    aux_sym_3898 hlo hlh hhi
  have hsA : ∑ α ∈ (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))), Cone.aux_sym_127 p n (b α) =
      primeNnrealSumDef p n (fun a : σ₀ => b (some (.inl a))) := by
    rw [Finset.sum_image (fun a _ a' _ h => by simpa using h)]
    rfl
  rw [hsA] at h_step_49974
  have h_step_39531 : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp T → Real.log y ≤ T := fun y hy h => by
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact aux_sym_4786
    · exact (Real.log_le_iff_le_exp h0).2 h
  have h_step_2206 : (1 + Fintype.card σ₀ : ℝ) ≤ c := by
    rw [hc, Fintype.card_option, Fintype.card_sum]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₁) : (0:ℝ) ≤ _)]
  have h_step_36334 : (Fintype.card σ₀ : ℝ) ≤ T := by linarith
  have h_step_51876 : H (fun ω => (R₂ ω, R₀ ω)) ≤ T ^ 2 := by
    have e : H (fun ω => (R₂ ω, R₀ ω)) = (1 + Fintype.card σ₀ : ℝ) * (n * Real.log p) := by
      rw [AuxNs2909.H h_step_33797, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_succ']
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      ring
    have : (1 + Fintype.card σ₀ : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul (h_step_2206.trans hcard) hn h_step_56121 aux_sym_4786
    rw [e, _root_.sq]
    exact this
  have h_step_13157 : 0 ≤ H (fun ω => (R₂ ω, R₀ ω)) := by
    rw [AuxNs2909.H h_step_33797]; exact Real.log_natCast_nonneg _
  have h_step_39565 : AuxNs2909 (aux_sym_352 L Z') := by
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × h_step_41925) × ((σ₁ → ZMod (p ^ n)) × h_step_39495)) ≃
        ((ZMod (p ^ n) × ZMod M × (σ₀ → ZMod (p ^ n)) × h_step_41925) × ((σ₁ → ZMod (p ^ n)) × h_step_39495)) :=
      { toFun := fun w => ((w.1.1, w.1.2, w.2.1.1, w.2.1.2), w.2.2)
        invFun := fun w => ((w.1.1, w.1.2.1), (w.1.2.2.1, w.1.2.2.2), w.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := aux_sym_1069.aux_lem_17925 aux_sym_9862 e
    exact (aux_sym_3104.1 (show AuxNs2909 (aux_sym_352 (aux_sym_352 L Z') fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω))
      from h)).1
  have h_step_20790 : aux_sym_2804 (aux_sym_9505 W (aux_sym_352 L Z')) ^ 2 ≤ (2 * T) ^ 2 := by
    rw [aux_eq_lem_12804 h_step_39565.1, AuxNs2909.H h_step_39565, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      ZMod.card, ZMod.card]
    exact log_le_lem_513 hT hn h_step_36334 hM h_step_44881
  have h_step_13830 : aux_sym_2804 u ≤ 2 * aux_sym_1872 * T := by
    have hF0 : 0 ≤ aux_sym_2804 (aux_sym_9505 W (aux_sym_352 L Z')) := dist_nonneg
    have aux_sym_2568 : aux_sym_2804 (aux_sym_9505 W (aux_sym_352 L Z')) ≤ 2 * T := (pow_le_pow_iff_left₀ hF0 (by linarith) two_ne_zero).1 h_step_20790
    rw [hu, aux_sym_10020.aux_eq_lem_14871, ht]
    have := mul_le_mul (hlh.trans hhi) aux_sym_2568 hF0 h_step_19939
    linarith only [this]
  have h_step_1004 : 0 ≤ aux_sym_2300 (8 * c * τ) (3 * T ^ 2) := Real.sqrt_nonneg _
  have aux_sym_9897 : √(c : ℝ) ≤ T := by
    calc √(c : ℝ) ≤ √(T ^ 2) := Real.sqrt_le_sqrt (hcard.trans (le_self_pow₀ hT two_ne_zero))
      _ = T := Real.sqrt_sq aux_sym_4786
  have h_step_26612 : aux_sym_2300 (8 * c * τ) (n * Real.log p) ≤ aux_sym_2300 (8 * c * τ) (3 * T ^ 2) := by
    unfold aux_sym_2300
    have aux_sym_10464 : T ≤ T ^ 2 := le_self_pow₀ hT two_ne_zero
    have h_step_29166 : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by linarith only [hn, aux_sym_10464, hT]
    have h_step_21241 := mul_le_mul_of_nonneg_left h_step_29166 hε0
    exact Real.sqrt_le_sqrt (by linarith only [h_step_21241])
  have h_step_17253 : aux_sym_4818 ≤ 4 * aux_sym_1872 * T * aux_sym_2300 (8 * c * τ) (3 * T ^ 2) := by
    rw [h_step_44293, h_step_16986]
    have : √(c : ℝ) * aux_sym_2300 (8 * c * τ) (n * Real.log p) ≤ T * aux_sym_2300 (8 * c * τ) (3 * T ^ 2) :=
      mul_le_mul aux_sym_9897 h_step_26612 (Real.sqrt_nonneg _) aux_sym_4786
    have h4 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * aux_sym_1872)
    linarith only [h4]
  have h_step_39659 : aux_sym_2733 ≤ aux_sym_1872 * T := by
    rw [h_step_16038, h_step_16986]
    have hs : √((c : ℝ) * n * Real.log p) ≤ T := by
      calc √((c : ℝ) * n * Real.log p) ≤ √(T ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            have : (c : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul hcard hn h_step_56121 aux_sym_4786
            rw [_root_.sq]
            linarith only [this]
        _ = T := Real.sqrt_sq aux_sym_4786
    exact mul_le_mul_of_nonneg_left hs h_step_19939
  have h_step_40890 := aux_le_lem_8543 (k := (N.card : ℝ)) (nu := aux_sym_2804 u) (by exact_mod_cast hk) h_step_19939 hT h_step_1004 h_step_17253 h_step_10436 h_step_39659 dist_nonneg h_step_13830
    hlo.le (hlh.trans hhi) h_step_13157 h_step_51876
  rw [ht] at h_step_49974 h_step_9040 hcomp
  unfold cardDef_67
  clear * - h_step_49974 h_step_9040 h1 h2 hcomp h_step_40890
  linarith only [h_step_49974, h_step_9040, h1, h2, hcomp, h_step_40890]

end aux_sym_9833
