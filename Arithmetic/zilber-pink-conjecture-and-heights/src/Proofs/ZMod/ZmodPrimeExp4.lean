module

public import Proofs.Metric.ZmodPrimeDistEq13
public import Proofs.Measure.MeasurableMeasureNnrealLe4
public import Proofs.ZMod.ZmodPrimeFinsetLe2
public import Proofs.Metric.ZmodDistLog12
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureMatrixRingHom5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.AuxNs5447
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D)
  {n : ℕ} {T aux_sym_1872 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

omit [W.IsDense] in
theorem aux_lem_10592 {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : auxDef_10189 Z Z') {y : W.M.F} (hy : aux_sym_34 Z y) :
    aux_sym_34 Z' y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem aux_lem_5839 {Γ Δ Θ : Type} {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} {C : aux_sym_1797 → Θ} (h : auxDef_10189 A B)
    (h' : auxDef_10189 B C) : auxDef_10189 A C :=
  fun ω ω' hω => h ω ω' (h' ω ω' hω)

def auxDef_4461 {G Θ : Type} [Zero G] (e : aux_sym_1797 → σ₁ → G) (Z₁ : aux_sym_1797 → Θ) (c : σ₁) : aux_sym_1797 → (σ₁ → G) × Θ :=
  fun ω => ((fun b' => if b' = c then 0 else e ω b'), Z₁ ω)

theorem aux_lem_5076 {G Θ : Type} [Fintype G] [Zero G] [Fintype Θ] {e : aux_sym_1797 → σ₁ → G} {Z₁ : aux_sym_1797 → Θ}
    (h : AuxNs2909 (aux_sym_352 e Z₁)) (c : σ₁) : Indep (fun ω => e ω c) (auxDef_4461 e Z₁ c) := by
  classical
  let f : (σ₁ → G) × Θ → G × (({b' // b' ≠ c} → G) × Θ) := fun x => (x.1 c, (fun b => x.1 b, x.2))
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨g, θ⟩ ⟨g', θ'⟩ hgg
      simp only [f, Prod.mk.injEq] at hgg
      obtain ⟨h1, h2, h3⟩ := hgg
      refine Prod.ext (funext fun b => ?_) h3
      by_cases hb : b = c
      · subst hb; exact h1
      · exact congrFun h2 ⟨b, hb⟩
    · rintro ⟨a, g, θ⟩
      refine ⟨(fun b => if hb : b = c then a else g ⟨b, hb⟩, θ), ?_⟩
      refine Prod.ext (by simp [f]) (Prod.ext (funext fun b => by simp [f, b.2]) rfl)
  have hu : AuxNs2909 (aux_sym_352 (fun ω => e ω c) (fun ω => ((fun b : {b' // b' ≠ c} => e ω b), Z₁ ω))) :=
    aux_sym_1069.aux_lem_17925 h (Equiv.ofBijective f hf)
  have hi := (aux_sym_3104.1 hu).2.2
  refine Indep.mono hi (aux_sym_1069.aux_lem_22342 _) ?_
  intro ω ω' hω
  simp only [Prod.mk.injEq] at hω
  obtain ⟨h1, h2⟩ := hω
  simp only [auxDef_4461, Prod.mk.injEq]
  refine ⟨funext fun b' => ?_, h2⟩
  by_cases hb : b' = c
  · simp [hb]
  · simp only [hb, ite_false]; exact congrFun h1 ⟨b', hb⟩

omit [Fintype σ₁] in
theorem aux_lem_17955 {G Θ : Type} [Zero G] (e : aux_sym_1797 → σ₁ → G) (Z₁ : aux_sym_1797 → Θ) (c : σ₁) :
    auxDef_10189 (aux_sym_352 (fun ω => e ω c) (auxDef_4461 e Z₁ c)) (aux_sym_352 e Z₁) ∧
      auxDef_10189 (aux_sym_352 e Z₁) (aux_sym_352 (fun ω => e ω c) (auxDef_4461 e Z₁ c)) := by
  classical
  constructor
  · intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    show (e ω c, auxDef_4461 e Z₁ c ω) = (e ω' c, auxDef_4461 e Z₁ c ω')
    simp only [auxDef_4461, hω.1, hω.2]
  · intro ω ω' hω
    simp only [auxDef_4461, Prod.mk.injEq] at hω
    obtain ⟨h1, h2, h3⟩ := hω
    simp only [Prod.mk.injEq, h3, and_true]
    funext b'
    by_cases hb : b' = c
    · subst hb; exact h1
    · have := congrFun h2 b'; simpa [hb] using this

open Classical in
theorem zmod_card_le_of_exp_lem_2 (hW : auxDef_5356) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, AuxNs5949 n (b α)) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (h_step_45899 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card) (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ aux_sym_1872)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_step_13612 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [Fintype h_step_39495] (X : aux_sym_1797 → ZMod M) (T₀ : aux_sym_1797 → h_step_41925) (T₁ : aux_sym_1797 → h_step_39495)
    (h_step_1663 : AuxNs2909 fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (h_step_44881 : (Fintype.card h_step_41925 : ℝ) ≤ Real.exp T) (h_step_49748 : (Fintype.card h_step_39495 : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ℤ) (hV : V none = aux_sym_1850 X)
    (h_step_47763 : ∀ a, Loc (V (some (.inl a))) ∧ auxDef_10189 (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ auxDef_10189 (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod (p ^ n)) (hE : AuxNs1163 τ E V) :
    ∃ (E' : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod (p ^ n)) (Δ : Type) (Z : aux_sym_1797 → Δ), (AuxNs2909 fun ω α => E' α ω) ∧
      Indep (E' (some (.inr j))) Z ∧
      (∀ b' : σ₁, b' ≠ j → ∃ (Δ' : Type) (Z' : aux_sym_1797 → Δ'), Indep (E' (some (.inr b'))) Z' ∧
        auxDef_10189 (aux_sym_352 (E' (some (.inr b'))) Z') (aux_sym_352 (E' (some (.inr j))) Z) ∧
        auxDef_10189 (aux_sym_352 (E' (some (.inr j))) Z) (aux_sym_352 (E' (some (.inr b'))) Z')) ∧
      aux_sym_2804 (Cone.aux_sym_8794 N (auxDef_1360 (zmodNnrealDef_33 S n b E none (some (.inr j))))) ^ 2 ≤
        aux_sym_2804 (Cone.aux_sym_8794 N (auxDef_1360 (zmodNnrealDef_33 S n b E' none (some (.inr j))))) ^ 2 +
          10 ^ 3 * aux_sym_1872 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * aux_sym_2300 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) ∧
      aux_sym_2804 (Cone.aux_sym_8794 (insert OnePoint.infty N) (Function.update (auxDef_1360 (zmodNnrealDef_33 S n b E' none (some (.inr j))))
              OnePoint.infty (hi.toNNReal • aux_sym_9505 W (aux_sym_352 (E' (some (.inr j))) Z)))) ^ 2 -
              10 ^ 3 * aux_sym_1872 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * aux_sym_2300 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) ≤
        aux_sym_2804 (Cone.aux_sym_8794 (insert OnePoint.infty N) (Function.update (auxDef_1360 (zmodNnrealDef_33 S n b E none (some (.inr j))))
          OnePoint.infty (hi.toNNReal • aux_sym_9505 W T₁))) ^ 2 := by
  classical
  have h_step_19939 : 0 ≤ aux_sym_1872 := by linarith
  set φ := aux_sym_2300 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) with h_step_6776
  have hφ : 0 ≤ φ := Real.sqrt_nonneg _
  clear_value φ
  have h_step_3873 : aux_sym_297 (fun ω => aux_sym_1850 (aux_sym_76 X (fun ω => (0 : ℤ) * V (some (.inr j)) ω)) ω ≠
      aux_sym_1850 X ω + (0 : ℤ) * V (some (.inr j)) ω) ≤ τ := by
    rw [aux_sym_1069.aux_eq_zero_lem_86]
    · exact hτ
    · intro ω
      simp only [ne_eq, zero_mul, add_zero, not_not]
      unfold aux_sym_76 aux_sym_1850
      simp
  obtain ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, h_step_16104, h_step_13923, h_step_311, h_step_29993, h_step_45126, hf1, h_step_5156, -, -⟩ :=
    zmod_card_le_lem_9 j X T₀ T₁ h_step_1663 V hV h_step_47763 hV₁ E hE 0 h_step_3873
  set e : aux_sym_1797 → σ₁ → ZMod (p ^ n) := fun ω b' => E'' (some (.inr b')) ω with he
  have hC : AuxNs2909 (aux_sym_352 e Z₁) := aux_sym_1069.aux_sym_10511 (aux_sym_1069.aux_sym_10511 h_step_29993)
  set aux_sym_2361 : aux_sym_1797 → (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) × ZMod M × h_step_41925 × h_step_39495 :=
    fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω) with h_step_15310
  have h_step_8238 : AuxNs2909 R₁ := aux_sym_1069.aux_sym_10511 (aux_sym_1069.aux_sym_10511 h_step_16104)
  have h_step_28421 : auxDef_10189 R₁ (fun ω => (R₂ ω, R₀ ω, R₁ ω)) := by
    intro ω ω' h; simp only [Prod.mk.injEq] at h; exact h.2.2
  have h_step_6788 : auxDef_10189 T₁ aux_sym_2361 := by
    intro ω ω' h; simp only [h_step_15310, Prod.mk.injEq] at h; exact h.2.2.2
  have h_step_24193 : Indep aux_sym_2361 R₁ := Indep.mono h_step_13923 (aux_sym_1069.aux_lem_22342 _) h_step_28421
  have hTR : Indep T₁ R₁ := Indep.mono h_step_13923 h_step_6788 h_step_28421
  have h_step_42668 : Loc T₁ := Loc.aux_decl_1006 h_step_24193.1 h_step_6788
  have hfix : ∀ v ∈ N, aux_sym_34 aux_sym_2361 (auxDef_1360 (zmodNnrealDef_33 S n b E none (some (.inr j))) v) := by
    intro v aux_sym_6589
    induction v using OnePoint.rec with
    | infty => exact absurd aux_sym_6589 h_step_45899
    | coe v0 =>
      show aux_sym_34 aux_sym_2361 (zmodNnrealDef_33 S n b E none (some (.inr j)) (v0.val : ℤ))
      have hu := of_zmod_lem_68 (i := (none : Option (σ₀ ⊕ σ₁))) (j := some (.inr j)) (by simp) hE.1
        (((v0.val : ℤ) : ZMod (p ^ n)))
      refine aux_lem_10592 ?_ (Cone.aux_lem_11205 S hb hu)
      intro ω ω' h
      simp only [h_step_15310, Prod.mk.injEq] at h
      funext α
      simp only [zmodDef_11, Function.update_apply]
      split_ifs with hα
      · show E none ω + _ * E (some (.inr j)) ω = E none ω' + _ * E (some (.inr j)) ω'
        rw [congrFun h.1 none, congrFun h.1 (some (.inr j))]
      · exact congrFun h.1 α
  have h_step_39879 : aux_sym_9505 W (aux_sym_352 (E'' (some (.inr j))) (auxDef_4461 e Z₁ j)) = aux_sym_9505 W (aux_sym_352 T₁ R₁) :=
    aux_eq_lem_12077 (aux_lem_5839 (aux_lem_17955 e Z₁ j).1 hf1) (aux_lem_5839 h_step_5156 (aux_lem_17955 e Z₁ j).2)
  have aux_sym_1930 : 0 ≤ (n : ℝ) * Real.log p := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have h_step_33525 : (Fintype.card σ₁ : ℝ) ≤ T := by
    refine le_trans ?_ hcard
    exact_mod_cast Fintype.card_le_of_injective (fun b' => some (Sum.inr b'))
      (fun x y h => by simpa using h)
  have h_step_46111 : Real.log (Fintype.card (σ₁ → ZMod (p ^ n))) ≤ T ^ 2 := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    have : (Fintype.card σ₁ : ℝ) * (n * Real.log p) ≤ T * T :=
      mul_le_mul h_step_33525 hn aux_sym_1930 (by linarith)
    nlinarith
  have h_step_51876 : H R₁ ≤ T ^ 2 := (log_card_le_lem_38 h_step_8238.1).trans h_step_46111
  have h_step_51170 : H (aux_sym_352 T₁ R₁) ≤ 2 * T ^ 2 := by
    have h1 := log_card_le_lem_38 (Loc.aux_sym_352 h_step_42668 h_step_8238.1)
    have : Nonempty h_step_39495 := ⟨T₁ (Classical.arbitrary aux_sym_1797)⟩
    have hpos : (0 : ℝ) < Fintype.card h_step_39495 := by exact_mod_cast Fintype.card_pos
    have h_step_47541 : (0 : ℝ) < Fintype.card (σ₁ → ZMod (p ^ n)) := by exact_mod_cast Fintype.card_pos
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul hpos.ne' h_step_47541.ne'] at h1
    have h2 : Real.log (Fintype.card h_step_39495) ≤ T := by
      calc Real.log (Fintype.card h_step_39495) ≤ Real.log (Real.exp T) := Real.log_le_log hpos h_step_49748
        _ = T := Real.log_exp T
    nlinarith
  have hu : aux_sym_2804 (hi.toNNReal • aux_sym_9505 W (aux_sym_352 T₁ R₁)) ≤ 2 * aux_sym_1872 * T := by
    rw [aux_eq_lem_14871]
    have hF : aux_sym_2804 (aux_sym_9505 W (aux_sym_352 T₁ R₁)) ≤ 2 * T := by
      have h1 := aux_eq_lem_12804 (W := W) (Loc.aux_sym_352 h_step_42668 h_step_8238.1)
      have h0 : 0 ≤ aux_sym_2804 (aux_sym_9505 W (aux_sym_352 T₁ R₁)) := dist_nonneg
      nlinarith
    have hhi : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
    rw [hhi]
    have h0 : 0 ≤ aux_sym_2804 (aux_sym_9505 W (aux_sym_352 T₁ R₁)) := dist_nonneg
    nlinarith
  have aux_sym_6142 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have aux_sym_10464 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have h_step_46906 : ∀ (s : ZMod (p ^ n)) α, aux_sym_297 (fun ω => zmodDef_11 E'' none (some (.inr j)) s α ω ≠
      zmodDef_11 E none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ := by
    intro s α; simpa [ne_comm] using h_step_45126 s α
  refine ⟨E'', _, auxDef_4461 e Z₁ j, h_step_311, aux_lem_5076 hC j,
    fun b' _ => ⟨_, auxDef_4461 e Z₁ b', aux_lem_5076 hC b',
      aux_lem_5839 (aux_lem_17955 e Z₁ b').1 (aux_lem_17955 e Z₁ j).2,
      aux_lem_5839 (aux_lem_17955 e Z₁ j).1 (aux_lem_17955 e Z₁ b').2⟩, ?_, ?_⟩
  ·
    have h1 := card_option_le_of_zmod_lem_4 S j b hT hn hcard hb aux_sym_6184 h_step_19939 hτ h_step_13612 E E'' hE.1 h_step_311 h_step_45126 N 0
      (by rw [show aux_sym_2804 (0 : W.M.F) = 0 from dist_self _]; positivity)
    have e1 : ∀ E₀ : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod (p ^ n),
        Function.update (auxDef_1360 (zmodNnrealDef_33 S n b E₀ none (some (.inr j)))) OnePoint.infty 0 =
          auxDef_1360 (zmodNnrealDef_33 S n b E₀ none (some (.inr j))) := fun _ => Function.update_eq_self_iff.2 rfl
    rw [e1, e1, ← h_step_6776] at h1
    have hB : 0 ≤ aux_sym_1872 ^ 2 := sq_nonneg _
    have s1 : aux_sym_1872 ^ 2 * T ^ 2 * φ ≤ aux_sym_1872 ^ 2 * T ^ 4 * φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aux_sym_10464 hB) hφ
    have aux_sym_7098 : (N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 4 * φ) :=
      mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
    have hX : 0 ≤ (N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 4 * φ) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg (by linarith) 4)) hφ)
    have hY : 0 ≤ aux_sym_1872 ^ 2 * T ^ 4 := by positivity
    have e2 : 16 * (N.card : ℝ) ^ 2 * aux_sym_1872 ^ 2 * T ^ 2 * φ = 16 * ((N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ)) := by
      ring
    have aux_sym_7858 : 10 ^ 3 * aux_sym_1872 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
        10 ^ 3 * (aux_sym_1872 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 4 * φ)) := by ring
    rw [e2] at h1
    rw [aux_sym_7858]
    linarith
  ·
    rw [h_step_39879]
    have h2 := card_option_le_of_zmod_lem_4 S j b hT hn hcard hb aux_sym_6184 h_step_19939 hτ h_step_13612 E'' E h_step_311 hE.1 h_step_46906 (insert OnePoint.infty N)
      _ hu
    rw [← h_step_6776, Finset.card_insert_of_notMem h_step_45899] at h2
    have h3 := of_zmod_nnreal_lem_77 h_step_45899 (auxDef_1360 (zmodNnrealDef_33 S n b E none (some (.inr j)))) h_step_42668 h_step_8238 h_step_24193 hTR
      hfix h_step_6788 hi.toNNReal
    have hhi : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
    rw [hhi] at h3
    have h4 : hi ^ 2 * H R₁ ≤ aux_sym_1872 ^ 2 * T ^ 2 := by
      have : hi ^ 2 ≤ aux_sym_1872 ^ 2 := by nlinarith
      calc hi ^ 2 * H R₁ ≤ hi ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left h_step_51876 (sq_nonneg _)
        _ ≤ aux_sym_1872 ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have h5 : 16 * ((N.card : ℝ) + 1) ^ 2 * aux_sym_1872 ^ 2 * T ^ 2 * φ + aux_sym_1872 ^ 2 * T ^ 2 ≤
        10 ^ 3 * aux_sym_1872 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) := by
      have hB : 0 ≤ aux_sym_1872 ^ 2 := sq_nonneg _
      have h_step_3248 : ((N.card : ℝ) + 1) ^ 2 ≤ 2 * N.card ^ 2 := by
        have h0 := mul_nonneg (sub_nonneg.2 aux_sym_6142) (by linarith : (0 : ℝ) ≤ N.card + 1)
        have aux_sym_6595 : 2 * (N.card : ℝ) ^ 2 - ((N.card : ℝ) + 1) ^ 2 = ((N.card : ℝ) - 3) * ((N.card : ℝ) + 1) + 2 := by
          ring
        linarith
      have hA : 0 ≤ aux_sym_1872 ^ 2 * T ^ 2 * φ := mul_nonneg (mul_nonneg hB (sq_nonneg _)) hφ
      have s0 : aux_sym_1872 ^ 2 * T ^ 2 ≤ aux_sym_1872 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left aux_sym_10464 hB
      have s1 : aux_sym_1872 ^ 2 * T ^ 2 * φ ≤ aux_sym_1872 ^ 2 * T ^ 4 * φ := mul_le_mul_of_nonneg_right s0 hφ
      have s2 : ((N.card : ℝ) + 1) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ) ≤ 2 * N.card ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ) :=
        mul_le_mul_of_nonneg_right h_step_3248 hA
      have aux_sym_7098 : (N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 4 * φ) :=
        mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
      have hX : 0 ≤ (N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 4 * φ) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg (by linarith) 4)) hφ)
      have e2 : 16 * ((N.card : ℝ) + 1) ^ 2 * aux_sym_1872 ^ 2 * T ^ 2 * φ + aux_sym_1872 ^ 2 * T ^ 2 =
          16 * (((N.card : ℝ) + 1) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ)) + aux_sym_1872 ^ 2 * T ^ 2 := by ring
      have aux_sym_7858 : 10 ^ 3 * aux_sym_1872 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
          10 ^ 3 * (aux_sym_1872 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 4 * φ)) := by ring
      have aux_sym_755 : 2 * (N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ) = 2 * ((N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ)) := by
        ring
      have hY : 0 ≤ aux_sym_1872 ^ 2 * T ^ 4 := mul_nonneg hB (pow_nonneg (by linarith) 4)
      rw [e2, aux_sym_7858]
      rw [aux_sym_755] at s2
      linarith
    push_cast at h2
    linarith

end aux_sym_9833.AuxNs5447
