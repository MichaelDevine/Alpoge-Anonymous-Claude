import Proofs.Calculus.DetComplexDeriv

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs32

open Set Filter Topology Metric
open AuxNs3968 (small ringHomDef_49)
open aux_sym_3661 (aux_sym_14 aux_sym_233 polyMatrixComplexDef_2)
open AuxNs3968 (small ringHomDef_49)
open aux_sym_3661 (aux_sym_14 aux_sym_233 polyMatrixComplexDef_2)

namespace AuxNs646

open AuxNs5459 (aux_sym_1914)

variable {X ι : Type}

theorem card_of_complex_finset_lem (c : ι → X → ℂ) (wt : ι → ℕ) (W : ℕ) (P : Finset ι) (x : X) :
    ∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p)) =
      aux_sym_5167.aux_sym_7962.aux_sym_273 (fun (i : Fin P.card) x =>
        c (P.equivFin.symm i).1 x ^ (W / wt (P.equivFin.symm i).1)) x := by
  simp only [aux_sym_5167.aux_sym_7962.aux_sym_273, aux_sym_1914]
  rw [← Finset.sum_coe_sort P]
  rw [Equiv.sum_comp P.equivFin.symm (fun p : P => ‖c p.1 x ^ (W / wt p.1)‖ ^ 2)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [norm_pow, ← pow_mul, mul_comm]

theorem aux_lem_28605 [TopologicalSpace X] {m : ℕ} (R : aux_sym_2191 X m) (hm : mvpolyPolyComplexDef_9)
    (hR : R.mvpolyEvalDef_9) (f : X → ℂ) (hf : R.AuxNs3221 f) (k : ℕ) : R.AuxNs3221 fun x => f x ^ k := by
  obtain ⟨h1, h2, h3, -⟩ := hm m X R hR
  induction k with
  | zero => exact h3 _ _ (h1 1) (fun x _ => by simp)
  | succ k ih => exact h3 _ _ (h2 _ _ ih hf).2 (fun x _ => by simp [pow_succ])

theorem aux_decl_1012 [TopologicalSpace X] {m : ℕ} (R : aux_sym_2191 X m) (hm : mvpolyPolyComplexDef_9)
    (hR : R.mvpolyEvalDef_9) (c : ι → X → ℂ) (wt : ι → ℕ) (W : ℕ) (P : Finset ι)
    (hc : ∀ p, R.AuxNs3221 (c p)) (hz : ∀ x ∈ R.Ω, ∃ p ∈ P, c p x ≠ 0) :
    R.AuxNs670 fun x => Real.log (∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p))) := by
  refine ⟨P.card, fun i x => c (P.equivFin.symm i).1 x ^ (W / wt (P.equivFin.symm i).1),
    fun i => aux_lem_28605 R hm hR _ (hc _) _, fun x hx => ?_⟩
  rw [← card_of_complex_finset_lem]
  refine ⟨?_, rfl⟩
  obtain ⟨p, hp, aux_sym_8036⟩ := hz x hx
  exact Finset.sum_pos' (fun i _ => by positivity)
    ⟨p, hp, pow_pos (norm_pos_iff.mpr aux_sym_8036) _⟩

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
    ‖c‖ ^ (2 * (W / w)) ≤ (max M 0) ^ (2 * (W / w)) * ‖s‖ ^ (-(2 * (W : ℝ) * aux_sym_1749)) := by
  have h_step_31256 : (w : ℝ) * ((W / w : ℕ) : ℝ) = W := by exact_mod_cast Nat.mul_div_cancel' hdvd
  have ht : 0 < ‖s‖ ^ ((w : ℝ) * aux_sym_1749) := Real.rpow_pos_of_pos hs _
  have h1 : ‖c‖ ≤ max M 0 * ‖s‖ ^ (-((w : ℝ) * aux_sym_1749)) := by
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, le_div_iff₀ ht]
    exact h.trans (le_max_left _ _)
  calc ‖c‖ ^ (2 * (W / w))
      ≤ (max M 0 * ‖s‖ ^ (-((w : ℝ) * aux_sym_1749))) ^ (2 * (W / w)) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (‖s‖ ^ _), ← Real.rpow_mul hs.le]
      congr 2
      push_cast
      linear_combination (-2 * aux_sym_1749) * h_step_31256

def size (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι) (W : ℕ) : X → ℝ :=
  fun x => Real.log (∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p)))

theorem le_of_complex_eventually_lem (σ : ℂ → X) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι) (W : ℕ) (aux_sym_1749 a : ℝ)
    (hP : ∀ p ∈ P, wt p ∣ W)
    (aux_sym_7472 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∃ p ∈ P, c p (σ s) ≠ 0)
    (hb : ∀ p, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖c p (σ s)‖ * ‖s‖ ^ ((wt p : ℝ) * aux_sym_1749) ≤ M)
    (ha : complexEventuallyNhdsDef_13 σ (size c wt P W) a) : -((W : ℝ) * aux_sym_1749) ≤ a := by
  choose M hM using hb
  obtain ⟨c0, hc0⟩ := ha
  have hK0 : 0 < 1 + ∑ p ∈ P, (max (M p) 0) ^ (2 * (W / wt p)) :=
    add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun p _ => pow_nonneg (le_max_right _ _) _)
  set K := 1 + ∑ p ∈ P, (max (M p) 0) ^ (2 * (W / wt p)) with hK
  have aux_sym_3246 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ p ∈ P,
      ‖c p (σ s)‖ * ‖s‖ ^ ((wt p : ℝ) * aux_sym_1749) ≤ M p :=
    (Filter.eventually_all_finset P).mpr fun p _ => hM p
  have h_step_7688 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 2 * (a + W * aux_sym_1749) * Real.log ‖s‖ ≤ Real.log K + c0 := by
    filter_upwards [aux_sym_3246, aux_sym_7472, hc0, eventually_mem_nhdsWithin] with s hs h_step_47494 aux_sym_9897 hs0
    have h_step_52723 : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have aux_sym_10764 : ∑ p ∈ P, ‖c p (σ s)‖ ^ (2 * (W / wt p)) ≤
        K * ‖s‖ ^ (-(2 * (W : ℝ) * aux_sym_1749)) := by
      calc ∑ p ∈ P, ‖c p (σ s)‖ ^ (2 * (W / wt p))
          ≤ ∑ p ∈ P, (max (M p) 0) ^ (2 * (W / wt p)) * ‖s‖ ^ (-(2 * (W : ℝ) * aux_sym_1749)) :=
            Finset.sum_le_sum fun p hp => aux_lem_8007 _ s h_step_52723 (wt p) W (hP p hp) aux_sym_1749 _ (hs p hp)
        _ ≤ K * ‖s‖ ^ (-(2 * (W : ℝ) * aux_sym_1749)) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith)
              (Real.rpow_nonneg h_step_52723.le _)
    have hpos : 0 < ∑ p ∈ P, ‖c p (σ s)‖ ^ (2 * (W / wt p)) := by
      obtain ⟨p, hp, aux_sym_8036⟩ := h_step_47494
      exact Finset.sum_pos' (fun i _ => by positivity)
        ⟨p, hp, pow_pos (norm_pos_iff.mpr aux_sym_8036) _⟩
    have aux_sym_5417 := Real.log_le_log hpos aux_sym_10764
    rw [Real.log_mul hK0.ne' (Real.rpow_pos_of_pos h_step_52723 _).ne', Real.log_rpow h_step_52723] at aux_sym_5417
    have hc := (abs_le.mp aux_sym_9897).1
    simp only [size] at hc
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

theorem aux_lem_28031 [TopologicalSpace X] {m : ℕ} (R : aux_sym_2191 X m) (hm : mvpolyPolyComplexDef_9)
    (hR : R.mvpolyEvalDef_9) (c : ι → X → ℂ) (wt : ι → ℕ) (W : ℕ) (P : Finset ι)
    (hc : ∀ p, R.AuxNs3221 (c p)) (hz : ∀ x ∈ R.Ω, ∃ p ∈ P, c p x ≠ 0) :
    R.AuxNs670 (size c wt P W) :=
  aux_decl_1012 R hm hR c wt W P hc hz

theorem le_of_complex_finset_lem_2 [TopologicalSpace X] (hL : AuxNs263) (hE : AuxStruct306) {k W E : ℕ}
    (U : aux_sym_2191 X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι)
    (hU : U.auxDef_10289) (hψ : U.AuxNs627 ψ) (hc : ∀ p, U.AuxNs3221 (c p))
    (hP : ∀ p ∈ P, wt p ∣ W) (hz : ∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0)
    (hC : ∀ C : aux_sym_2191 X 1, C.mvpolyEvalDef_9 → (∀ f, U.AuxNs3221 f → C.AuxNs3221 f) →
      (∀ σ, C.auxDef_9398 σ → U.auxDef_9398 σ) → auxDef_11617 C ψ c wt E)
    (aux_sym_995 : aux_sym_2191 X 1) (h_step_8071 : aux_sym_995.mvpolyEvalDef_9) (hsub : aux_sym_995.Ω ⊆ U.Ω)
    (hp : ∀ i, aux_sym_995.AuxNs3221 fun y => U.p y i) :
    0 ≤ aux_sym_995.aux_sym_327 (((W * (1 + E) : ℕ) : ℝ) • ψ - size c wt P W) := by
  obtain ⟨h_step_35866, hMod, -, h_step_32598⟩ := (hE.blocks.aux_sym_5318 (k + 1) X U hU.1).2 1 X aux_sym_995 id h_step_8071
    continuousOn_id (fun x hx => hsub hx) hp
  have aux_sym_446 : ∀ p, aux_sym_995.AuxNs3221 (c p) := fun p => hMod _ (hc p)
  have h_step_47212 : aux_sym_995.AuxNs627 ψ := h_step_32598 ψ hψ
  have h_step_31574 : aux_sym_995.AuxNs670 (size c wt P W) :=
    aux_lem_28031 aux_sym_995 hL.aux_sym_11016 h_step_8071 c wt W P aux_sym_446 (fun x hx => hz x (hsub hx))
  have hβ : aux_sym_995.AuxNs627 ((((W * (1 + E) : ℕ) : ℝ)) • ψ - size c wt P W) := by
    unfold aux_sym_2191.AuxNs627 at h_step_47212 ⊢
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h_step_47212) (Submodule.subset_span h_step_31574)
  obtain ⟨m, h_step_4973, e, σ, r, h_step_13132⟩ := hL.aux_sym_1207 X aux_sym_995 h_step_8071
  obtain ⟨b, v, hsum, hbv⟩ :=
    hC aux_sym_995 h_step_8071 (fun f hf => hMod f hf) (fun σ hσ => h_step_35866 σ hσ) m h_step_4973 e σ r h_step_13132
  obtain ⟨-, -, -, aux_sym_755, aux_sym_6595, -, -⟩ := hL.fld_1389 X aux_sym_995 m h_step_4973 e σ r h_step_8071 h_step_13132
  choose a ha using fun i => aux_sym_755 (size c wt P W) i (Submodule.subset_span h_step_31574)
  have aux_sym_1561 : ∀ i, -((W : ℝ) * (b i + v i)) ≤ a i := by
    intro i
    obtain ⟨he, -, -, hmem⟩ := h_step_13132.2.2.1 i
    refine le_of_complex_eventually_lem (σ i) c wt P W (b i + v i) (a i) hP ?_ (hbv i).2.2 (ha i)
    filter_upwards [complex_nhds_ne_lem_3 he h_step_13132.1] with s hs
    exact hz _ (hsub (hmem s hs).1)
  have hcont := ((hL.aux_sym_11016 1 X aux_sym_995 h_step_8071).2.2.2.2.2.2.2.2 _ hβ).1
  have aux_sym_8921 := aux_sym_6595 _ (fun i => (((W * (1 + E) : ℕ) : ℝ)) * (-b i) - a i) hcont
    (fun i => aux_lem_6933 _ (hbv i).2.1 (ha i))
  rw [(hL.degree X aux_sym_995 h_step_8071).1 _ _ aux_sym_8921]
  have h1 : ∑ i, (-((W : ℝ) * (b i + v i))) ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => aux_sym_1561 i
  have e1 : ∑ i, ((((W * (1 + E) : ℕ) : ℝ)) * (-b i) - a i) =
      -((((W * (1 + E) : ℕ) : ℝ)) * ∑ i, b i) - ∑ i, a i := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp [mul_neg]
  have e2 : ∑ i, (-((W : ℝ) * (b i + v i))) = -((W : ℝ) * ∑ i, b i) - W * ∑ i, v i := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
  have h_step_25290 : (((W * (1 + E) : ℕ) : ℝ)) = W * (1 + (E : ℝ)) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h_step_30850 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hsum h_step_30850
  rw [e1, h_step_25290]
  rw [e2] at h1
  nlinarith

theorem le_of_complex_finset_lem_5 [TopologicalSpace X] (hL : AuxNs263) (hE : AuxStruct306) {k W E : ℕ}
    (U : aux_sym_2191 X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι)
    (hU : U.auxDef_10289) (hψ : U.AuxNs627 ψ) (hc : ∀ p, U.AuxNs3221 (c p))
    (hP : ∀ p ∈ P, wt p ∣ W) (hz : ∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0)
    (hC : ∀ C : aux_sym_2191 X 1, C.mvpolyEvalDef_9 → (∀ f, U.AuxNs3221 f → C.AuxNs3221 f) →
      (∀ σ, C.auxDef_9398 σ → U.auxDef_9398 σ) → auxDef_11617 C ψ c wt E)
    (V : aux_sym_2191 X (k + 1)) (J : X → ℂ) (hV : U.auxDef_8378 V J) :
    0 ≤ V.aux_sym_8850 (((W * (1 + E) : ℕ) : ℝ) • ψ - size c wt P W) := by
  unfold aux_sym_2191.aux_sym_8850
  apply Real.sSup_nonneg
  intro b hb
  have hb' : ∀ᶠ L in aux_sym_51 k,
      (V.aux_sym_215 L).aux_sym_327 ((((W * (1 + E) : ℕ) : ℝ)) • ψ - size c wt P W) = b := hb
  obtain ⟨hVs, -, ⟨h, -, h_step_54887, -⟩, h_step_45070, -⟩ := hV
  have h_step_39849 := (hL.line k).2.2.2.2.2 X V hVs
  have := (hL.line k).1
  obtain ⟨L, h_step_47151, h_step_3799, -, -, h_step_9496, -⟩ := (hb'.and h_step_39849).exists
  rw [← h_step_47151]
  have h_step_14736 : ∀ i, U.AuxNs3221 fun x => U.p x i := fun i => by
    simpa using (hL.aux_sym_11016 (k + 1) X U hU.1).1 (MvPolynomial.X i)
  refine le_of_complex_finset_lem_2 hL hE U ψ c wt P hU hψ hc hP hz hC (V.aux_sym_215 L) h_step_3799 ?_ ?_
  · intro x hx
    have hx' : x ∈ V.Ω := hx.1
    rw [h_step_54887] at hx'
    exact hx'.1
  · intro i
    exact h_step_9496 _ (h_step_45070 _ (h_step_14736 i))

theorem aux_sym_939 [TopologicalSpace X] (hL : AuxNs263) {k W E : ℕ}
    (U : aux_sym_2191 X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι)
    (hU : U.auxDef_10289) (hψ : U.AuxNs627 ψ) (hc : ∀ p, U.AuxNs3221 (c p))
    (hz : ∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0) :
    U.AuxNs627 ((((W * (1 + E) : ℕ) : ℝ)) • ψ - size c wt P W) := by
  have h_step_31574 := aux_lem_28031 U hL.aux_sym_11016 hU.1 c wt W P hc hz
  unfold aux_sym_2191.AuxNs627 at hψ ⊢
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span h_step_31574)

end AuxNs646

theorem AuxNs646 : auxDef_14100 := by
  intro hL hE k W E X ι _ U ψ c wt P hU hψ hc _ hP hz hC ε hε
  rw [← Nat.cast_smul_eq_nsmul ℝ (W * (1 + E)) ψ]
  exact hE.blocks.dual k X U _ hU (AuxNs646.aux_sym_939 (E := E) hL U ψ c wt P hU hψ hc hz)
    (Or.inr fun V J hV =>
      AuxNs646.le_of_complex_finset_lem_5 hL hE U ψ c wt P hU hψ hc hP hz hC V J hV) ε hε

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs32
