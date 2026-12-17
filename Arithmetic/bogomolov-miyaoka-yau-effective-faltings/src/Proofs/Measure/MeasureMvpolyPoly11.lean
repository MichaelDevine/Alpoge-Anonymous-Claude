import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.Measure.MeasureIntegralMvpoly7

noncomputable section

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs6093

variable {X : Type} {g : ℕ}

theorem card_of_complex_finset_lem (C : X → AuxStruct209 ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (x : X) :
    aux_sym_5167.aux_sym_7962.aux_sym_273 (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) x =
      aux_sym_5167.aux_sym_7962.aux_sym_273 (fun (i : Fin P.card) x => (C x).c (P.equivFin.symm i).1.1
        (P.equivFin.symm i).1.2 ^ (W / (P.equivFin.symm i).1.2)) x := by
  simp only [aux_sym_5167.aux_sym_7962.aux_sym_273, aux_sym_1914]
  exact (Equiv.sum_comp P.equivFin.symm
    (fun p : P => ‖(C x).c p.1.1 p.1.2 ^ (W / p.1.2)‖ ^ 2)).symm

theorem aux_lem_28605 [TopologicalSpace X] {m : ℕ} (R : aux_sym_2191 X m) (hm : mvpolyPolyComplexDef_9)
    (hR : R.mvpolyEvalDef_9) (f : X → ℂ) (hf : R.AuxNs3221 f) (k : ℕ) : R.AuxNs3221 fun x => f x ^ k := by
  obtain ⟨h1, h2, h3, -⟩ := hm m X R hR
  induction k with
  | zero => exact h3 _ _ (h1 1) (fun x _ => by simp)
  | succ k ih => exact h3 _ _ (h2 _ _ ih hf).2 (fun x _ => by simp [pow_succ])

theorem aux_decl_1012 [TopologicalSpace X] {m : ℕ} (R : aux_sym_2191 X m) (hm : mvpolyPolyComplexDef_9)
    (hR : R.mvpolyEvalDef_9) (C : X → AuxStruct209 ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ)
    (hc : ∀ j (w : ℤ), R.AuxNs3221 fun x => (C x).c j w)
    (hz : ∀ x ∈ R.Ω, ∃ p ∈ P, (C x).c p.1 p.2 ≠ 0) : R.AuxNs670 (auxDef_6808 C P W) := by
  refine ⟨P.card, fun i x => (C x).c (P.equivFin.symm i).1.1 (P.equivFin.symm i).1.2 ^
    (W / (P.equivFin.symm i).1.2), fun i => aux_lem_28605 R hm hR _ (hc _ _) _, fun x hx => ?_⟩
  refine ⟨?_, by simp only [auxDef_6808]; rw [card_of_complex_finset_lem]⟩
  rw [← card_of_complex_finset_lem]
  obtain ⟨p, hp, aux_sym_8036⟩ := hz x hx
  simp only [aux_sym_5167.aux_sym_7962.aux_sym_273, aux_sym_1914]
  exact Finset.sum_pos' (fun i _ => by positivity)
    ⟨⟨p, hp⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (pow_ne_zero _ aux_sym_8036)) 2⟩

theorem aux_lem_6933 {σ : ℂ → X} {φ χ : X → ℝ} {a b : ℝ} (t : ℝ) (hφ : complexEventuallyNhdsDef_13 σ φ a)
    (hχ : complexEventuallyNhdsDef_13 σ χ b) : complexEventuallyNhdsDef_13 σ (t • φ - χ) (t * a - b) := by
  obtain ⟨c1, h1⟩ := hφ
  obtain ⟨c2, h2⟩ := hχ
  refine ⟨|t| * c1 + c2, (h1.and h2).mono fun s hs => ?_⟩
  obtain ⟨hs1, aux_sym_4074⟩ := hs
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have e : t * φ (σ s) - χ (σ s) - (t * a - b) * Real.log (‖s‖ ^ 2) =
      t * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) - (χ (σ s) - b * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  have aux_sym_5336 : |t * (φ (σ s) - a * Real.log (‖s‖ ^ 2))| ≤ |t| * c1 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs1 (abs_nonneg t)
  obtain ⟨aux_sym_5555, aux_sym_3657⟩ := abs_le.mp aux_sym_5336
  obtain ⟨aux_sym_9236, aux_sym_4183⟩ := abs_le.mp aux_sym_4074
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem aux_lem_8007 (c s : ℂ) (hs : 0 < ‖s‖) (w W : ℕ) (hdvd : w ∣ W) (aux_sym_1749 M : ℝ)
    (h : ‖c‖ * ‖s‖ ^ ((w : ℝ) * aux_sym_1749) ≤ M) :
    ‖c ^ (W / w)‖ ^ 2 ≤ (max M 0) ^ (2 * (W / w)) * ‖s‖ ^ (-(2 * (W : ℝ) * aux_sym_1749)) := by
  have h_step_31256 : (w : ℝ) * ((W / w : ℕ) : ℝ) = W := by exact_mod_cast Nat.mul_div_cancel' hdvd
  have ht : 0 < ‖s‖ ^ ((w : ℝ) * aux_sym_1749) := Real.rpow_pos_of_pos hs _
  have h1 : ‖c‖ ≤ max M 0 * ‖s‖ ^ (-((w : ℝ) * aux_sym_1749)) := by
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, le_div_iff₀ ht]
    exact h.trans (le_max_left _ _)
  calc ‖c ^ (W / w)‖ ^ 2 = ‖c‖ ^ (2 * (W / w)) := by rw [norm_pow, ← pow_mul, mul_comm]
    _ ≤ (max M 0 * ‖s‖ ^ (-((w : ℝ) * aux_sym_1749))) ^ (2 * (W / w)) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (‖s‖ ^ _), ← Real.rpow_mul hs.le]
      congr 2
      push_cast
      linear_combination (-2 * aux_sym_1749) * h_step_31256

theorem le_of_complex_eventually_lem (σ : ℂ → X) (C : X → AuxStruct209 ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (aux_sym_1749 a : ℝ)
    (hP : ∀ p ∈ P, p.2 ∣ W)
    (aux_sym_7472 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∃ p ∈ P, (C (σ s)).c p.1 p.2 ≠ 0)
    (hb : ∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ s)).c j w‖ * ‖s‖ ^ ((w : ℝ) * aux_sym_1749) ≤ M)
    (ha : complexEventuallyNhdsDef_13 σ (auxDef_6808 C P W) a) : -((W : ℝ) * aux_sym_1749) ≤ a := by
  choose M hM using hb
  obtain ⟨c0, hc0⟩ := ha
  have hK0 : 0 < 1 + ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun p _ => pow_nonneg (le_max_right _ _) _)
  set K := 1 + ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) with hK
  have aux_sym_3246 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ p : P,
      ‖(C (σ s)).c p.1.1 p.1.2‖ * ‖s‖ ^ ((p.1.2 : ℝ) * aux_sym_1749) ≤ M p.1.1 p.1.2 :=
    Filter.eventually_all.mpr fun p => hM _ _
  have h_step_7688 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 2 * (a + W * aux_sym_1749) * Real.log ‖s‖ ≤ Real.log K + c0 := by
    filter_upwards [aux_sym_3246, aux_sym_7472, hc0, eventually_mem_nhdsWithin] with s hs h_step_47494 aux_sym_9897 hs0
    have h_step_52723 : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have aux_sym_10764 : aux_sym_5167.aux_sym_7962.aux_sym_273 (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) (σ s) ≤
        K * ‖s‖ ^ (-(2 * (W : ℝ) * aux_sym_1749)) := by
      simp only [aux_sym_5167.aux_sym_7962.aux_sym_273, aux_sym_1914]
      calc ∑ p : P, ‖(C (σ s)).c p.1.1 p.1.2 ^ (W / p.1.2)‖ ^ 2
          ≤ ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) * ‖s‖ ^ (-(2 * (W : ℝ) * aux_sym_1749)) :=
            Finset.sum_le_sum fun p _ => aux_lem_8007 _ s h_step_52723 p.1.2 W (hP _ p.2) aux_sym_1749 _ (hs p)
        _ ≤ K * ‖s‖ ^ (-(2 * (W : ℝ) * aux_sym_1749)) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith)
              (Real.rpow_nonneg h_step_52723.le _)
    have hpos :
        0 < aux_sym_5167.aux_sym_7962.aux_sym_273 (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) (σ s) := by
      obtain ⟨p, hp, aux_sym_8036⟩ := h_step_47494
      simp only [aux_sym_5167.aux_sym_7962.aux_sym_273, aux_sym_1914]
      exact Finset.sum_pos' (fun i _ => by positivity)
        ⟨⟨p, hp⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (pow_ne_zero _ aux_sym_8036)) 2⟩
    have aux_sym_5417 := Real.log_le_log hpos aux_sym_10764
    rw [Real.log_mul hK0.ne' (Real.rpow_pos_of_pos h_step_52723 _).ne', Real.log_rpow h_step_52723] at aux_sym_5417
    have hc := (abs_le.mp aux_sym_9897).1
    simp only [auxDef_6808] at hc
    rw [Real.log_pow] at hc
    push_cast at hc
    nlinarith
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hd : a + W * aux_sym_1749 < 0 := by linarith
  have hlim : Tendsto (fun s : ℂ => Real.log ‖s‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have aux_sym_398 := hlim.eventually (eventually_le_atBot ((Real.log K + c0) / (2 * (a + W * aux_sym_1749)) - 1))
  obtain ⟨s, h1, h2⟩ := (h_step_7688.and aux_sym_398).exists
  have h3 : 2 * (a + W * aux_sym_1749) * ((Real.log K + c0) / (2 * (a + W * aux_sym_1749)) - 1) ≤
      2 * (a + W * aux_sym_1749) * Real.log ‖s‖ := mul_le_mul_of_nonpos_left h2 (by linarith)
  have hx : 2 * (a + W * aux_sym_1749) * ((Real.log K + c0) / (2 * (a + W * aux_sym_1749))) = Real.log K + c0 := by
    have aux_sym_8036 : a + W * aux_sym_1749 ≠ 0 := hd.ne
    field_simp
  rw [mul_sub, hx] at h3
  linarith

theorem complex_nhds_ne_lem_3 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ complexNormDef_42 e r := by
  have h0 : (fun s : ℂ => ‖s‖ ^ e) 0 < r := by simpa [zero_pow he.ne'] using hr
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r :=
    (continuous_norm.pow e).continuousAt (Iio_mem_nhds h0)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hs0
  exact ⟨hs0, hs⟩

theorem le_of_complex_finset_lem_2 [TopologicalSpace X] (hL : AuxNs263) (hE : AuxStruct306) (hX : AuxNs6362) {n W : ℕ}
    (U : aux_sym_2191 X (n + 1)) (C : X → AuxStruct209 ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.auxDef_10289) (hN : ComplexFinsetStruct U C G ψ) (hW : complexFinsetDef_17 U C P W)
    (aux_sym_995 : aux_sym_2191 X 1) (h_step_8071 : aux_sym_995.mvpolyEvalDef_9) (hsub : aux_sym_995.Ω ⊆ U.Ω)
    (hp : ∀ i, aux_sym_995.AuxNs3221 fun y => U.p y i) :
    0 ≤ aux_sym_995.aux_sym_327 (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - auxDef_6808 C P W) := by
  obtain ⟨h_step_35866, hMod, -, h_step_32598⟩ := (hE.aux_sym_5318 (n + 1) X U hU.1).2 1 X aux_sym_995 id h_step_8071 continuousOn_id
    (fun x hx => hsub hx) hp
  have hc : ∀ j (w : ℤ), aux_sym_995.AuxNs3221 fun x => (C x).c j w := fun j w => hMod _ (hN.aux_sym_11016 j w)
  have hψ : aux_sym_995.AuxNs627 ψ := h_step_32598 ψ hN.aux_sym_939
  have h_step_13391 : ComplexFinsetStruct aux_sym_995 C G ψ :=
    ⟨hN.pos, hN.fibre, hc, hψ, fun σ hσ => hN.model σ (h_step_35866 σ hσ)⟩
  have h_step_31574 : aux_sym_995.AuxNs670 (auxDef_6808 C P W) :=
    aux_decl_1012 aux_sym_995 hL.aux_sym_11016 h_step_8071 C P W hc (fun x hx => hW.2.2 x (hsub hx))
  have hβ : aux_sym_995.AuxNs627 ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - auxDef_6808 C P W) := by
    unfold aux_sym_2191.AuxNs627 at hψ ⊢
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span h_step_31574)
  obtain ⟨k, h_step_4973, e, σ, r, h_step_13132⟩ := hL.aux_sym_1207 X aux_sym_995 h_step_8071
  obtain ⟨b, v, hsum, hbv⟩ := hX g X aux_sym_995 C G ψ k h_step_4973 e σ r h_step_8071 h_step_13132 h_step_13391
  obtain ⟨-, -, -, aux_sym_755, aux_sym_6595, -, -⟩ := hL.fld_1389 X aux_sym_995 k h_step_4973 e σ r h_step_8071 h_step_13132
  choose a ha using fun i => aux_sym_755 (auxDef_6808 C P W) i (Submodule.subset_span h_step_31574)
  have hP : ∀ p ∈ P, p.2 ∣ W := hW.2.1
  have aux_sym_1561 : ∀ i, -((W : ℝ) * (b i + v i)) ≤ a i := by
    intro i
    obtain ⟨he, -, -, hmem⟩ := h_step_13132.2.2.1 i
    refine le_of_complex_eventually_lem (σ i) C P W (b i + v i) (a i) hP ?_ (hbv i).2.2 (ha i)
    filter_upwards [complex_nhds_ne_lem_3 he h_step_13132.1] with s hs
    exact hW.2.2 _ (hsub (hmem s hs).1)
  have hcont := ((hL.aux_sym_11016 1 X aux_sym_995 h_step_8071).2.2.2.2.2.2.2.2 _ hβ).1
  have aux_sym_8921 := aux_sym_6595 _ (fun i => (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * (-b i) - a i) hcont
    (fun i => aux_lem_6933 _ (hbv i).2.1 (ha i))
  rw [(hL.degree X aux_sym_995 h_step_8071).1 _ _ aux_sym_8921]
  have h1 : ∑ i, (-((W : ℝ) * (b i + v i))) ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => aux_sym_1561 i
  have e1 : ∑ i, ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * (-b i) - a i) =
      -((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * ∑ i, b i) - ∑ i, a i := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp [mul_neg]
  have e2 : ∑ i, (-((W : ℝ) * (b i + v i))) = -((W : ℝ) * ∑ i, b i) - W * ∑ i, v i := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
  have h_step_25290 : (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) = W * (1 + ((∑ i ∈ G, i : ℕ) : ℝ)) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h_step_30850 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hsum h_step_30850
  rw [e1, h_step_25290]
  rw [e2] at h1
  nlinarith

theorem le_of_complex_finset_lem_5 [TopologicalSpace X] (hL : AuxNs263) (hE : AuxStruct306) (hX : AuxNs6362) {n W : ℕ}
    (U : aux_sym_2191 X (n + 1)) (C : X → AuxStruct209 ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.auxDef_10289) (hN : ComplexFinsetStruct U C G ψ) (hW : complexFinsetDef_17 U C P W)
    (V : aux_sym_2191 X (n + 1)) (J : X → ℂ) (hV : U.auxDef_8378 V J) :
    0 ≤ V.aux_sym_8850 (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - auxDef_6808 C P W) := by
  unfold aux_sym_2191.aux_sym_8850
  apply Real.sSup_nonneg
  intro b hb
  have hb' : ∀ᶠ L in aux_sym_51 n,
      (V.aux_sym_215 L).aux_sym_327 ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - auxDef_6808 C P W) = b := hb
  obtain ⟨hVs, -, ⟨h, -, h_step_54887, -⟩, h_step_45070, -⟩ := hV
  have h_step_39849 := (hL.line n).2.2.2.2.2 X V hVs
  have := (hL.line n).1
  obtain ⟨L, h_step_47151, h_step_3799, -, -, h_step_9496, -⟩ := (hb'.and h_step_39849).exists
  rw [← h_step_47151]
  have h_step_14736 : ∀ i, U.AuxNs3221 fun x => U.p x i := fun i => by
    simpa using (hL.aux_sym_11016 (n + 1) X U hU.1).1 (MvPolynomial.X i)
  refine le_of_complex_finset_lem_2 hL hE hX U C G ψ P hU hN hW (V.aux_sym_215 L) h_step_3799 ?_ ?_
  · intro x hx
    have hx' : x ∈ V.Ω := hx.1
    rw [h_step_54887] at hx'
    exact hx'.1
  · intro i
    exact h_step_9496 _ (h_step_45070 _ (h_step_14736 i))

theorem aux_sym_939 [TopologicalSpace X] (hL : AuxNs263) {n W : ℕ}
    (U : aux_sym_2191 X (n + 1)) (C : X → AuxStruct209 ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.auxDef_10289) (hN : ComplexFinsetStruct U C G ψ) (hW : complexFinsetDef_17 U C P W) :
    U.AuxNs627 ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - auxDef_6808 C P W) := by
  have h_step_31574 := aux_decl_1012 U hL.aux_sym_11016 hU.1 C P W hN.aux_sym_11016 hW.2.2
  have hψ := hN.aux_sym_939
  unfold aux_sym_2191.AuxNs627 at hψ ⊢
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span h_step_31574)

end AuxNs6093

theorem AuxNs6093 : auxDef_8800 := by
  intro hL hE hX n g W X _ U C G ψ P hU hN hW ε hε
  exact hE.dual n X U _ hU (AuxNs6093.aux_sym_939 hL U C G ψ P hU hN hW)
    (Or.inr fun V J hV => AuxNs6093.le_of_complex_finset_lem_5 hL hE hX U C G ψ P hU hN hW V J hV) ε hε

end aux_sym_5167.aux_sym_7962.aux_sym_3661
