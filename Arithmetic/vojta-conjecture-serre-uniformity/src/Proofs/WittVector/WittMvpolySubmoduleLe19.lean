module
public import Proofs.WittVector.WittNumberFieldPlace5
public import Proofs.General.AuxLeLemmas21
public import Proofs.WittVector.WittMvpolySubmodule24

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V aux_sym_5167.V.aux_sym_309 aux_sym_5167.V.aux_sym_309.AuxNs6365

private theorem aux_le_lem_2231 {G G' : ℕ → ℕ} (hL : Lift G G') {n k g : ℕ} (hn : n ≤ g) (hk : k ≤ g) :
    n * k + 2 + g ≤ G' g := by
  have hG := hL.1
  have h_step_41092 : n ≤ G^[0] g := hn
  have h_step_12740 : k ≤ G^[0] g := hk
  have h1 : n * k ≤ G^[1] g := hG.aux_sym_351 h_step_41092 h_step_12740
  have h2 : 2 ≤ G^[1] g := by
    have := hG.aux_le_lem_2123 g
    simp only [Function.iterate_one]
    omega
  have h3 : g ≤ G^[1] g := hG.aux_sym_582 1 g
  exact hL.le (hG.aux_sym_266 (hG.aux_sym_266 h1 h2) (hG.up h3 (by norm_num))) (by norm_num)

open Classical in
theorem aux_lem_31272 : auxDef_5168 := by
  intro aux_sym_6476 G G' hL bound γ σ ν ζ φ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ h_step_26664 _ p _ c' c hc m Q A R h
    h0 he h_step_36098 h_step_10155 τ s s' hs hτ k'' hk''
  have hg := (bound (Option γ) (aux_sym_311 (σ ⊕ ν) φ) cof g h_step_26664).1
  replace hk'' : n * k + 2 + g ≤ k'' := (aux_le_lem_2231 hL (by omega) (by omega)).trans hk''
  obtain ⟨-, -, -, aux_sym_3375, h_step_45022⟩ := aux_sym_6476 p (aux_sym_1256.aux_sym_7932 p) n
  choose R' hR' using fun i f => h_step_45022 k (R i f) hn ((h_step_10155 i).2 f).1
  choose A' hA' using fun i => h_step_45022 k (A i) hn (h_step_10155 i).1
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have aux_sym_6804 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_2555 : ∀ i f b, pull p _ n (aux_sym_7033 (ι := σ ⊕ ν) b f) (R' i f) ∈
      submoduleDef_45 p (fun _ => n) (aux_sym_1256.aux_sym_7932 p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (aux_sym_3375 _ (aux_injective_lem_285 b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact AuxNs2845.aux_mem_lem_382 (hR' i f).1)
  have h_step_39682 : ∀ i j b, sumDef_153 p (aux_sym_1256.aux_sym_7932 p) n (ι := σ ⊕ ν) j b (R' i) ∈
      submoduleDef_45 p (fun _ => n) (aux_sym_1256.aux_sym_7932 p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => aux_sym_3570 (aux_mem_lem_1088 hn _) (h_step_2555 i f b)
  have h_step_8181 : ∀ i f, pull p _ n (aux_sym_7033 (ι := σ ⊕ ν) true f) (R' i f) ∈
      submoduleDef_45 p (fun _ => n) (aux_sym_1256.aux_sym_7932 p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (aux_sym_3375 _ (aux_injective_lem_285 true f)).1 τ _ _ (aux_mem_lem_2085 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_1256.aux_sym_7932 p) S]
      (x : aux_sym_3628 p (aux_sym_311 (σ ⊕ ν) φ ⊕ auxDef_230 ζ φ) S),
      (wittMvpolyRingHomDef p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, wittMvpolyRingHomDef p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        wittMvpolyRingHomDef p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (aux_sym_1256.aux_sym_7932 p) _ x (optionDef_148 p _ n (R' i) -
        auxDef_7583 p _ n (.inl (.inr (.inr 0))) * optionDef_149 p _ n (R' i)) = 0) ∧
      ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_5221 p _ n (β := auxDef_230 ζ φ) (specialize c' den) *
          aux_sym_2528 p _ _ (rename (fun s => Sum.inl (aux_sym_311.aux_sym_167 s)) (aux_sym_45 e h)) -
        ∑ i, pull p _ n Sum.inl (auxDef_1304 p _ n c' cof (A' i)) * optionDef_148 p _ n (R' i)) = 0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
    simp only [witt_alg_hom_of_mvpoly_lem_5] at h0 hrel
    set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c' g) with h_step_13127
    set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c g) with hcc
    have hden : IsUnit (aux_sym_636 cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨h_step_2604, h_step_7920⟩ := hN.exists_left_inv
    have h_step_53345 : h_step_2604 * x (.inl (.inl none)) = 1 := h_step_7920
    set t : σ ⊕ ν → WittVector p S := fun l => h_step_2604 * x (.inl (.inl (some l))) with h_step_26333
    have h_step_35289 : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * h_step_53345
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -aux_sym_636 cc t (𝒜.W.coeff 0) with h_step_22945
    have hΘ : mvpolyPolyEvalDef_14 cc t Θ 𝒜.W = 0 := by
      rw [mvpolyPolyEvalDef_14, 𝒜.monic.eq_X_add_C hW]
      simp [h_step_22945]
    obtain ⟨hunit, aux_sym_8526, h_step_17762⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ h_step_35289 ht hΘ
    obtain ⟨-, -, hD, hB, h_step_13830, -, -⟩ := hunit.1 hden
    obtain ⟨hz, aux_sym_4735⟩ := (h_step_17762 hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz aux_sym_4735 aux_sym_8526 h_step_13830
    obtain ⟨h_step_20719, h_step_12262⟩ := hD.exists_left_inv
    have hQ : ∀ i f, ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (Q i) =
        wittRingHomDef_4 p n S (h_step_20719 * mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f)) *
          ev (aux_sym_1256.aux_sym_7932 p) _ (fun j => h_step_20719 * mvpolyPolyEvalDef_14 cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
      ((h_step_10155 i).2 f).2 S t Θ _ _ (coeff_ne_zero_of_witt_lem hD) hΘ
        (fun j => aux_eq_lem_7217 h_step_12262 _) (aux_eq_lem_7217 h_step_12262 _)
    have h_step_22276 : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (aux_sym_311.aux_decl_360 f b)) * (h_step_20719 * mvpolyPolyEvalDef_14 cc t Θ (𝒜.z f j)) := fun f b j => by
      linear_combination h_step_20719 * hz f b j - x (.inr (some (f, b, j))) * h_step_12262
    have h_step_37551 : ∀ i f b, ev (aux_sym_1256.aux_sym_7932 p) _ x (pull p _ n (aux_sym_7033 b f) (R' i f)) =
        wittRingHomDef_4 p n S (x (.inl (aux_sym_311.aux_decl_360 f b))) ^ (n * k) *
          ev (aux_sym_1256.aux_sym_7932 p) _ (fun j => h_step_20719 * mvpolyPolyEvalDef_14 cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
      rw [(aux_sym_3375 _ (aux_injective_lem_285 b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ aux_sym_7033 b f) _ (coeff_ne_zero_of_witt_lem (h_step_13830 f b)) (fun j => h_step_22276 f b j)
    have hd : wittRingHomDef_4 p n S h_step_20719 * wittRingHomDef_4 p n S (aux_sym_636 cc t 𝒜.D) = 1 := by
      rw [← map_mul, h_step_12262, map_one]
    have aux_sym_5369 : ∀ i f b, ev (aux_sym_1256.aux_sym_7932 p) _ x (pull p _ n (aux_sym_7033 b f) (R' i f)) *
        wittRingHomDef_4 p n S (mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f)) = wittRingHomDef_4 p n S (x (.inl (aux_sym_311.aux_decl_360 f b))) ^ (n * k) *
          wittRingHomDef_4 p n S (aux_sym_636 cc t 𝒜.D) * ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (Q i) := fun i f b => by
      rw [h_step_37551, hQ i f, map_mul]
      linear_combination -(wittRingHomDef_4 p n S (x (.inl (aux_sym_311.aux_decl_360 f b))) ^ (n * k) *
        wittRingHomDef_4 p n S (mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f)) *
        ev (aux_sym_1256.aux_sym_7932 p) _ (fun j => h_step_20719 * mvpolyPolyEvalDef_14 cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, wittRingHomDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (aux_sym_1256.aux_sym_7932 p) _ x (pull p _ n (aux_sym_7033 b f) (R' i f))) *
          ∏ f, wittRingHomDef_4 p n S (mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f)) =
        wittRingHomDef_4 p n S (auxDef_8776 (n * k) (x ∘ Sum.inl) (aux_sym_636 cc t 𝒜.D) (fun f => mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f)) j b) *
          ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
      simp only [auxDef_8776, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul, Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (wittRingHomDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, wittRingHomDef_4 p n S (mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f'))) * aux_sym_5369 i f b
    have aux_sym_8200 : ∏ f, wittRingHomDef_4 p n S (mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (wittRingHomDef_4 p n S)).ne_zero
    have h_step_8508 := congrArg (wittRingHomDef_4 p n S) aux_sym_4735
    have h_step_16967 := congrArg (wittRingHomDef_4 p n S) aux_sym_8526
    simp only [map_mul, map_add, map_pow, map_prod] at h_step_8508 h_step_16967
    have h_step_28025 : ∀ i (j : Fin 4) b, ev (aux_sym_1256.aux_sym_7932 p) _ x (sumDef_153 p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, wittRingHomDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (aux_sym_1256.aux_sym_7932 p) _ x (pull p _ n (aux_sym_7033 b f) (R' i f)) := fun i j b => by
      simp only [sumDef_153, map_sum, map_mul, aux_eq_lem_2330 hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, optionDef_148, optionDef_149, map_mul, map_add, map_mul, h_step_28025, h_step_28025, aux_eq_lem_2330 hn,
        aux_eq_lem_2330 hn, aux_eq_lem_2330 hn]
      refine (mul_left_inj' aux_sym_8200).1 ?_
      rw [zero_mul]
      linear_combination wittRingHomDef_4 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        wittRingHomDef_4 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        wittRingHomDef_4 p n S (x (.inl (.inr (.inr 0)))) * wittRingHomDef_4 p n S (x (.inr none)) * hL i 2 true +
        ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (Q i) * h_step_8508
    ·
      have h_step_40096 : ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_5221 p _ n (β := auxDef_230 ζ φ) (specialize c' den)) =
          wittRingHomDef_4 p n S (aux_sym_636 cS (x ∘ Sum.inl) den) := by
        rw [aux_sym_5221, map_pow, coeff_of_witt_mvpoly_lem_2 hn Sum.inl, witt_alg_hom_of_mvpoly_lem_5]
        rfl
      have h_step_29025 := of_mvpoly_lem_300 (K := aux_sym_1256.aux_sym_7932 p) hn (fun l => t (.inl l)) h
      have h_step_15420 : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : aux_sym_311 (σ ⊕ ν) φ ⊕ auxDef_230 ζ φ => n) x
          (aux_sym_2528 p _ _ (rename (fun s => Sum.inl (aux_sym_311.aux_sym_167 s)) (aux_sym_45 e h))) =
          wittRingHomDef_4 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (A i) *
            ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (Q i) := by
        rw [of_mvpoly_lem_300 hn, aeval_rename, aeval_eq_lem_106 he _ (fun l => wittRingHomDef_4 p n S (t (.inl l))) (fun l => by
          show wittRingHomDef_4 p n S (x (.inl (.inl (some (.inl l))))) =
            wittRingHomDef_4 p n S (x (.inl (.inl none))) * wittRingHomDef_4 p n S (t (.inl l))
          rw [ht', map_mul])]
        rw [← h_step_29025, h_step_36098, map_sum]
        simp only [map_mul]
        rfl
      have hAv : ∀ i, ev (aux_sym_1256.aux_sym_7932 p) _ x (pull p _ n Sum.inl (auxDef_1304 p _ n c' cof (A' i))) =
          wittRingHomDef_4 p n S (aux_sym_636 cS (x ∘ Sum.inl) cof) * (wittRingHomDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(aux_sym_3375 _ Sum.inl_injective).2.2.1, auxDef_1304, map_mul, map_pow,
          coeff_of_witt_mvpoly_lem_2 hn (fun a => a), (aux_sym_3375 _ aux_injective_lem_175).2.2.1, witt_alg_hom_of_mvpoly_lem_5,
          (hA' i).2.2 S ((x ∘ Sum.inl) ∘ aux_sym_311.aux_sym_167) (fun l => t (.inl l)) (coeff_ne_zero_of_witt_lem hN)
            (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, h_step_40096, h_step_15420, map_sum]
      simp only [map_mul, hAv, optionDef_148, aux_eq_lem_2330 hn, h_step_28025]
      refine (mul_left_inj' aux_sym_8200).1 ?_
      rw [zero_mul]
      have hs : (∑ i, wittRingHomDef_4 p n S (aux_sym_636 cS (x ∘ Sum.inl) cof) * (wittRingHomDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (A i)) * (wittRingHomDef_4 p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, wittRingHomDef_4 p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (aux_sym_1256.aux_sym_7932 p) _ x (pull p _ n (aux_sym_7033 true f) (R' i f)))) *
            ∏ f, wittRingHomDef_4 p n S (mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f)) =
          wittRingHomDef_4 p n S (aux_sym_636 cS (x ∘ Sum.inl) cof) * wittRingHomDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
            wittRingHomDef_4 p n S (x (.inl (.inr (.inr 1)))) * wittRingHomDef_4 p n S (auxDef_8776 (n * k) (x ∘ Sum.inl)
              (aux_sym_636 cc t 𝒜.D) (fun f => mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (A i) * ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (Q i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (wittRingHomDef_4 p n S (aux_sym_636 cS (x ∘ Sum.inl) cof) * wittRingHomDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (A i) * wittRingHomDef_4 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (A i) *
        ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (Q i)) * h_step_16967 - hs
  refine ⟨m, fun i => optionDef_148 p _ n (R' i), fun i => optionDef_149 p _ n (R' i),
    fun i => auxDef_1304 p _ n c' cof (A' i), aux_sym_45 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    ne_zero_of_mvpoly_lem_31 he h0, aux_sym_301 he,
    of_witt_mvpoly_lem_8 fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine aux_sym_3449 (aux_sym_3570 (aux_mem_lem_555 hn τ _) (Submodule.sum_mem _ fun f _ =>
      aux_sym_3570 (aux_sym_3449 (aux_mem_lem_555 hn τ _) (hτ f).2.1) (h_step_8181 i f))) (le_of_eq ?_)
    ring
  · exact aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1088 hn _) (h_step_39682 i 2 true)) (by linarith)
  · exact add_mem (aux_sym_3449 (h_step_39682 i 3 false) (by linarith))
      (aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1088 hn _) (h_step_39682 i 2 true)) (by linarith))
  · refine aux_sym_3449 (aux_sym_3570 (coeff_mem_of_witt_mvpoly_lem_5 hn _)
      ((aux_sym_3375 _ aux_injective_lem_175).1 1 _ _ (by rw [Pi.one_comp]; exact AuxNs2845.aux_mem_lem_382 (hA' i).1))) ?_
    have := hg (WittVector p (aux_sym_1256.aux_sym_7932 p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ g := by exact_mod_cast this
    linarith
  · exact of_witt_mvpoly_lem_8 fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end aux_sym_5167.V.aux_sym_7037.AuxNs207
