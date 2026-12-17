module
public import Proofs.Measure.MeasureGaloisNumberField347
public import Proofs.Measure.MeasurePolyDet3
public import Proofs.Measure.MeasureIntegralPolyEq3
public import Proofs.Metric.ZmodPrimeDistNe4
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureZmodNnreal36
public import Proofs.Measure.MeasurableMeasureIntegralEqZero7
public import Proofs.Measure.MeasurableMeasureIntegral124
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Measure.MeasureFilterDistEq13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs17
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem zmod_finset_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod p)) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') :
    aux_sym_10283 p (Finset.univ.image fun v => ((c v : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)))
        (fun s => if h : ∃ v, ((c v : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = s then x (c h.choose) else 0) OnePoint.infty =
      aux_sym_312 p (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))) (auxDef_1360 x) OnePoint.infty := by
  have h_step_36340 : Function.Injective (algebraMap (ZMod p) (aux_sym_7932 p)) := (algebraMap (ZMod p) (aux_sym_7932 p)).injective
  have hcast : ∀ n : ℤ, aux_sym_138 (K := aux_sym_7932 p) p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
    intro n
    simp [aux_sym_138, map_intCast]
  have hinf : aux_sym_138 (K := aux_sym_7932 p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := rfl
  unfold aux_sym_312
  rw [hinf]
  have hN : (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))).map (aux_sym_138 (K := aux_sym_7932 p) p) =
      Finset.univ.image fun v => ((c v : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply aux_eq_lem_12947
  intro v aux_sym_6589
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 aux_sym_6589
  have hex : ∃ i', ((c i' : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = ((c i : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := ⟨i, rfl⟩
  rw [dite_cond_eq_true (eq_true hex)]
  have hi : hex.choose = i := by
    apply hc
    have h2 : ((c hex.choose : aux_sym_7932 p)) = (c i : aux_sym_7932 p) := OnePoint.coe_injective hex.choose_spec
    apply h_step_36340
    simpa [map_intCast] using h2
  rw [hi]
  have hinv : Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) ((c i : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) =
      ((c i : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hcast (c i)]
    exact Function.leftInverse_invFun (aux_sym_138 (K := aux_sym_7932 p) p).injective _
  simp only [hinv, auxDef_1360, OnePoint.elim_some]
  apply hx
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem eq_of_zmod_prime_lem_7 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}
    (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, AuxNs5949 n (a k)) {F : aux_sym_1797 → κ → ZMod (p ^ n)} (hF : AuxNs2909 F) :
    Cone.aux_decl_413 S n (fun i => a (e i)) (fun ω i => F ω (e i)) = Cone.aux_decl_413 S n a F := by
  have hU := (aux_iff_lem_1763 (E := fun k ω => F ω k)).1 hF
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 hU.2 (x := fun k => zmodPrimeNnrealDef_6 S n (a k) fun ω => F ω k) fun k =>
    ⟨(Cone.aux_sym_460 S (ha k)).aux_sym_3123 _ (hU.1 k), (Cone.aux_sym_460 S (ha k)).eqv.aux_sym_35 (hU.1 k)⟩
  have h := h_step_11735.eq_of_finset_lem_98 e.toEmbedding (t := Finset.univ) (u := fun k => zmodPrimeNnrealDef_6 S n (a k) fun ω => F ω k)
    fun i _ => hmem _
  rw [Finset.map_univ_equiv] at h
  exact h.symm

open Classical in
theorem dist_nnreal_le_of_alg_hom_lem (w : AuxNs1686 L) (P : Nat.Primes) (hP : P ∈ w.aux_sym_5458) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {T aux_sym_1872 e₁ e : ℝ} (hT : 1 ≤ T) (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (aux_sym_5829 : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, AuxNs5949 n (b i)) (h_step_876 : 1 ≤ aux_sym_1872)
    (aux_sym_6184 : ∀ i m μ, (b i m μ : ℝ) ≤ aux_sym_1872) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j), aux_sym_5829) m μ ≤ b (none, aux_sym_5829) m μ ∧
      b (none, aux_sym_5829) (m + 1) μ ≤ b (some (.inr j), aux_sym_5829) m μ) {k : ℕ} (hk : 3 ≤ k)
    (aux_sym_3898 : ∀ m μ, (b (none, aux_sym_5829) m μ : ℝ) - b (some (.inr j), aux_sym_5829) m μ ≠ 0 → μ ≤ aux_sym_1872 ∧
      2 * μ / k ≤ (b (none, aux_sym_5829) m μ : ℝ) - b (some (.inr j), aux_sym_5829) m μ ∧
      (b (none, aux_sym_5829) m μ : ℝ) - b (some (.inr j), aux_sym_5829) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2909 fun o i => E i o)
    (c : Fin k → ℤ) (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.W.M.F)
    (aux_sym_9320 : ∀ v, dist (w.aux_sym_27 P (z v))
      (w.aux_sym_345.aux_decl_413 P n b (zmodDef_11 E (none, aux_sym_5829) (some (.inr j), aux_sym_5829) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (x : w.W.M.F)
    (hx : dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_413 P n (b ∘ Equiv.swap (none, aux_sym_5829) (some (.inr j), aux_sym_5829)) E) ≤ e) :
    dist (aux_sym_10283 (P : ℕ) (Finset.univ.image fun v => ((c v : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
        (fun s => if h : ∃ v, ((c v : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = s then w.aux_sym_27 P (z h.choose) else 0)
        OnePoint.infty)
      (w.aux_sym_27 P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * aux_sym_1872 * T + k * e := by
  classical
  have := (w.core P).dense
  have aux_sym_6142 : 0 < k := by omega
  have hij : ((none, aux_sym_5829) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), aux_sym_5829) := by simp
  set x' : ℤ → (w.core P).W'.M.F := zmodNnrealDef_33 (w.sys P h7) n b E (none, aux_sym_5829) (some (.inr j), aux_sym_5829) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have h_step_45899 : OnePoint.infty ∉ N := by
    simp [hN]
  have aux_sym_9068 : 3 ≤ N.card := hNcard ▸ hk
  have h_step_24109 : ∀ m μ, (b (none, aux_sym_5829) m μ : ℝ) - b (some (.inr j), aux_sym_5829) m μ ≠ 0 → μ ≤ aux_sym_1872 ∧
      2 * μ / N.card ≤ (b (none, aux_sym_5829) m μ : ℝ) - b (some (.inr j), aux_sym_5829) m μ ∧
      (b (none, aux_sym_5829) m μ : ℝ) - b (some (.inr j), aux_sym_5829) m μ ≤ μ := by
    intro m μ hd
    rw [hNcard]
    exact aux_sym_3898 m μ hd
  have h_step_19939 : 0 < aux_sym_1872 := by linarith
  have hw := of_zmod_log_lem_17 (w.sys P h7) b N w.aux_sym_545 hT hn hij hcard hb aux_sym_6184 hsupp hint h_step_45899 aux_sym_9068 h_step_24109 h_step_19939 E hE
  have hinf := dist_nnreal_le_of_zmod_lem_2 (w.sys P h7) b N w.aux_sym_545 hT hn hij hcard hb aux_sym_6184 hsupp hint h_step_45899 aux_sym_9068 h_step_24109
    h_step_19939 E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, -⟩ := hw
  rw [hNcard] at hinf
  have h_step_14909 : ∀ s : ℤ, w.aux_sym_345.aux_decl_413 P n b (zmodDef_11 E (none, aux_sym_5829) (some (.inr j), aux_sym_5829) (s : ZMod ((P : ℕ) ^ n))) =
      (w.core P).aux_decl_62 (x' s) := by
    intro s
    rw [aux_sym_9833.AuxNs1686.eq_of_zmod_nnreal_lem_18 w.aux_sym_345 P h7]
    rfl
  set N' : Finset (OnePoint (aux_sym_7243 P)) := Finset.univ.image fun v => ((c v : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) with hN'
  set y : OnePoint (aux_sym_7243 P) → (w.core P).W'.M.F :=
    fun s => if h : ∃ v, ((c v : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = s then x' (c h.choose) else 0 with hy
  set M₀ : (w.core P).W'.M.F := Cone.aux_decl_413 (w.sys P h7) n b
    (fun ω α => E (Equiv.swap (none, aux_sym_5829) (some (.inr j), aux_sym_5829) α) ω) with h_step_7816
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (aux_sym_9320 ⟨0, aux_sym_6142⟩)
  have e1 : dist (aux_sym_10283 (P : ℕ) N'
      (fun s => if h : ∃ v, ((c v : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = s then w.aux_sym_27 P (z h.choose) else 0)
      OnePoint.infty) (aux_sym_10283 (P : ℕ) N' (fun s => (w.core P).aux_decl_62 (y s)) OnePoint.infty) ≤ k * e₁ := by
    refine (dist_sum_le_lem_6 _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ N', e₁ := by
          apply Finset.sum_le_sum
          intro v aux_sym_6589
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 aux_sym_6589
          have hex : ∃ i', ((c i' : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = ((c i : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) := ⟨i, rfl⟩
          simp only [hy]
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          rw [← h_step_14909]
          exact aux_sym_9320 _
      _ = N'.card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (aux_sym_10283 (P : ℕ) N' (fun s => (w.core P).aux_decl_62 (y s)) OnePoint.infty)
      ((w.core P).aux_decl_62 ((k : ℝ≥0) • M₀)) ≤ 2 * aux_sym_1872 * T := by
    have hh : aux_sym_10283 (P : ℕ) N' (fun s => (w.core P).aux_decl_62 (y s)) OnePoint.infty =
        (w.core P).aux_decl_62 (aux_sym_10283 (P : ℕ) N' y OnePoint.infty) :=
      aux_eq_lem_12801 (P : ℕ) N' y OnePoint.infty (w.core P).φ ((w.core P).aux_sym_6360 Unit)
    have hR' : aux_sym_10283 (P : ℕ) N' y OnePoint.infty = aux_sym_312 (P : ℕ) N (auxDef_1360 x') OnePoint.infty :=
      zmod_finset_eq_of_prime_lem_2 c hc x' hcong
    rw [hh, (w.core P).aux_lem_6748.dist_eq, hR']
    exact hinf
  have aux_sym_7858 : dist ((w.core P).aux_decl_62 ((k : ℝ≥0) • M₀)) (w.aux_sym_27 P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).aux_decl_62 ((k : ℝ≥0) • M₀) = (k : ℝ≥0) • (w.core P).aux_decl_62 M₀ := by
      simp only [Core.aux_decl_62]
      exact aux_sym_3844.aux_sym_10195 _ _ _ _
    have aux_sym_8919 := eq_of_zmod_prime_lem_7 (w.sys P h7) (Equiv.swap (none, aux_sym_5829) (some (.inr j), aux_sym_5829))
      (a := b ∘ Equiv.swap (none, aux_sym_5829) (some (.inr j), aux_sym_5829)) (fun _ => hb _) hE
    simp only [Function.comp_apply, Equiv.swap_apply_self] at aux_sym_8919
    have hM : (w.core P).aux_decl_62 M₀ = w.aux_sym_345.aux_decl_413 P n (b ∘ Equiv.swap (none, aux_sym_5829) (some (.inr j), aux_sym_5829)) E := by
      rw [aux_sym_9833.AuxNs1686.eq_of_zmod_nnreal_lem_18 w.aux_sym_345 P h7, h_step_7816, aux_sym_8919]
      rfl
    rw [hi, w.aux_sym_925 P, aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm, hM]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ _ := dist_triangle4 _ (aux_sym_10283 (P : ℕ) N' (fun s => (w.core P).aux_decl_62 (y s)) OnePoint.infty)
        ((w.core P).aux_decl_62 ((k : ℝ≥0) • M₀)) _
    _ ≤ k * e₁ + 2 * aux_sym_1872 * T + k * e := by linarith

end aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs17
