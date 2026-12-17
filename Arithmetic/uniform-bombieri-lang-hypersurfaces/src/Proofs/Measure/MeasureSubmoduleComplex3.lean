import Proofs.Derivation.DerivationSubalgebraComplex
import Proofs.Galois.GaloisMvpolyRingHom2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_279
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem aux_lem_19057 (U : aux_sym_2191 X n) : U.AuxNs151 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' ({x} : Set X)) :=
    ⟨fun a b => Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm)⟩
  refine ⟨Subsingleton.discreteTopology, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_⟩
  refine ⟨{ toFun := fun e => (⟨e.1, trivial⟩, ⟨x, rfl⟩)
            invFun := fun p => ⟨p.1.1, trivial⟩
            left_inv := fun e => rfl
            right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
            continuous_toFun := (continuous_subtype_val.subtype_mk _).prodMk continuous_const
            continuous_invFun := (continuous_subtype_val.comp continuous_fst).subtype_mk _ }, fun e => rfl⟩

private theorem norm_exp_le_of_complex_lem_42 {A S : Set X} {f : X → ℂ} {φ : X → ℝ} {D : ℝ} (hf : ContinuousOn f A)
    (hφ : ContinuousOn φ A) (hSA : S ⊆ A) (h_step_109 : A ⊆ closure S)
    (h : ∀ x ∈ S, ‖f x‖ ^ 2 ≤ D * Real.exp (φ x)) : ∀ x ∈ A, ‖f x‖ ^ 2 ≤ D * Real.exp (φ x) := by
  intro x hx
  have h1 : ContinuousWithinAt (fun y => ‖f y‖ ^ 2) S x := ((hf x hx).norm.pow 2).mono hSA
  have h2 : ContinuousWithinAt (fun y => D * Real.exp (φ y)) S x :=
    (continuousWithinAt_const.mul (hφ x hx).rexp).mono hSA
  exact h1.closure_le (h_step_109 hx) h2 h

private theorem norm_le_of_dist_lem {c ζ : AuxStruct22 n} {r : ℝ} (h : ζ ∈ ball c r) :
    aux_sym_1914 ζ ≤ n * (‖c‖ + r) ^ 2 := by
  have hζ : ‖ζ‖ ≤ ‖c‖ + r := by
    have := mem_ball_iff_norm.mp h
    calc ‖ζ‖ = ‖c + (ζ - c)‖ := by rw [add_sub_cancel]
      _ ≤ ‖c‖ + ‖ζ - c‖ := norm_add_le _ _
      _ ≤ ‖c‖ + r := by linarith
  calc aux_sym_1914 ζ = ∑ i, ‖ζ i‖ ^ 2 := rfl
    _ ≤ ∑ _i : Fin n, (‖c‖ + r) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm ζ i).trans hζ) 2
    _ = n * (‖c‖ + r) ^ 2 := by simp

private theorem aux_lem_9343 {U : aux_sym_2191 X n} {T : AuxNs444 X n} (hT : T.AuxNs6217 U) {x : X} (hx : x ∈ T.V.Ω)
    (hb : T.V.p x ∈ ball T.c T.r) : T.V.p x ∈ T.aux_sym_94 := by
  refine ⟨ball_subset_ball (by linarith [hT.2.1]) hb, hT.1.1.2.1 x hx⟩

private theorem aux_le_lem_7880 {S G2 aux_sym_2033 h_step_44556 B K : ℝ} (hS : 0 ≤ S) (aux_sym_5952 : 0 < aux_sym_2033) (hB : 0 ≤ B)
    (aux_sym_8090 : G2 * aux_sym_2033 ≤ B * h_step_44556) (hj : S * h_step_44556 ≤ K * aux_sym_2033) : S * G2 ≤ B * K := by
  refine le_of_mul_le_mul_right ?_ aux_sym_5952
  calc S * G2 * aux_sym_2033 = S * (G2 * aux_sym_2033) := by ring
    _ ≤ S * (B * h_step_44556) := mul_le_mul_of_nonneg_left aux_sym_8090 hS
    _ = B * (S * h_step_44556) := by ring
    _ ≤ B * (K * aux_sym_2033) := mul_le_mul_of_nonneg_left hj hB
    _ = B * K * aux_sym_2033 := by ring

private theorem norm_exp_le_of_complex_lem_24 {a H t : ℝ} {m : ℕ} {z : ℂ} (hz : z ≠ 0) (h : |a - Real.log (‖z‖ ^ 2)| ≤ H)
    (ht : 0 ≤ t) : t * Real.exp (m * a) ≤ Real.exp (m * H) * (t * ‖z‖ ^ (2 * m)) := by
  have hz2 : 0 < ‖z‖ ^ 2 := by positivity
  have hle : Real.exp (a - H) ≤ ‖z‖ ^ 2 := by
    rw [← Real.exp_log hz2]
    exact Real.exp_le_exp.mpr (by linarith [le_abs_self (a - Real.log (‖z‖ ^ 2))])
  have aux_sym_5406 : Real.exp (m * (a - H)) ≤ ‖z‖ ^ (2 * m) := by
    rw [Real.exp_nat_mul, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hle m
  calc t * Real.exp (m * a) = t * (Real.exp (m * H) * Real.exp (m * (a - H))) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ t * (Real.exp (m * H) * ‖z‖ ^ (2 * m)) := by gcongr
    _ = Real.exp (m * H) * (t * ‖z‖ ^ (2 * m)) := by ring

private theorem norm_exp_le_of_measure_lem_2 (aux_sym_8186 : AuxNs263) {U V : aux_sym_2191 X n} {J : X → ℂ} (hU : U.auxDef_10289)
    (hV : U.auxDef_8378 V J) (h_step_30039 : volume (U.p '' {x ∈ U.Ω | x ∉ V.Ω}) = 0) {G g : X → ℂ} {φ : X → ℝ}
    (hG : ContinuousOn G V.Ω) (hφ : ContinuousOn φ V.Ω) (h_step_47354 : ∀ x ∈ V.Ω, g x = G x * J x) :
    U.aux_sym_127 (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) ≤
      V.aux_sym_127 (fun x => ‖G x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
  classical
  obtain ⟨-, -, -, hcov⟩ := aux_sym_8186.change n X U V J hU hV
  obtain ⟨-, -, -, h_step_42243, -⟩ := hcov X id 1 (aux_lem_19057 U)
  set h : X → ℝ≥0∞ := fun x => ‖G x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) with hh
  have aux_sym_4336 : ∀ x, h x = ENNReal.ofReal (‖G x‖ ^ 2 * Real.exp (-φ x)) := by
    intro x
    rw [hh, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hcont : ContinuousOn h (id ⁻¹' V.Ω) := by
    have : h = fun x => ENNReal.ofReal (‖G x‖ ^ 2 * Real.exp (-φ x)) := funext aux_sym_4336
    rw [this]
    exact ENNReal.continuous_ofReal.comp_continuousOn ((hG.norm.pow 2).mul hφ.neg.rexp)
  have hV' : V.aux_sym_127 h = U.aux_sym_127 (fun z => ‖J z‖ₑ ^ 2 * h z) := h_step_42243 h hcont
  rw [hV']
  have hae : ∀ᵐ ξ ∂(volume : Measure (AuxStruct22 n)), ξ ∉ U.p '' {x ∈ U.Ω | x ∉ V.Ω} :=
    measure_eq_zero_iff_ae_notMem.1 h_step_30039
  unfold aux_sym_2191.aux_sym_127
  refine lintegral_mono_ae (hae.mono fun ξ hξ => ENNReal.tsum_le_tsum fun x => le_of_eq ?_)
  have hxV : (x : X) ∈ V.Ω := by
    by_contra hx
    exact hξ ⟨x, ⟨x.2.1, hx⟩, x.2.2⟩
  dsimp only
  rw [h_step_47354 x hxV, enorm_mul, mul_pow]
  simp only [hh]
  ring

omit [TopologicalSpace X] in
private theorem complex_norm_le_lem_38 {V : aux_sym_2191 X n} {r k c : ℕ} (s : Fin r → X → ℂ) (σ F : X → ℂ) (φ φ₁ α : X → ℝ)
    {A P t : ℝ} (hk : 0 < k) (hA : 0 < A) (hP : 0 ≤ P) (ht : 0 ≤ t)
    (hφ₁ : ∀ x, φ₁ x = φ x + ((c * (n + 1) : ℕ) : ℝ) * α x)
    (hs : ∀ x ∈ V.Ω, aux_sym_273 s x ≤ A * Real.exp (k * φ x))
    (h_step_12109 : ∀ x ∈ V.Ω, ‖σ x‖ ^ (2 * c) * (1 + aux_sym_1914 (V.p x)) ≤ P * Real.exp (c * α x)) :
    V.aux_sym_127 (fun x => ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-φ₁ x))) ≤
      ENNReal.ofReal (t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹) *
        V.aux_sym_127 (fun x => ‖F x‖ₑ ^ 2 * V.aux_decl_192 s (k : ℝ)⁻¹ (n + 1) x) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have aux_sym_2202 : ∀ x ∈ V.Ω, ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-φ₁ x)) ≤
        ENNReal.ofReal (t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹) * (‖F x‖ₑ ^ 2 * V.aux_decl_192 s (k : ℝ)⁻¹ (n + 1) x) := by
    intro x hx
    have hN : 0 < 1 + aux_sym_1914 (V.p x) := by unfold aux_sym_1914; positivity
    have hL : ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) =
        ENNReal.ofReal (t * (‖σ x‖ ^ (2 * c)) ^ (n + 1) * ‖F x‖ ^ 2 * Real.exp (-φ₁ x)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        mul_pow, Real.sq_sqrt ht, ← pow_mul, ← pow_mul]
      ring_nf
    rw [hL]
    have aux_sym_10215 : (‖σ x‖ ^ (2 * c)) ^ (n + 1) * (1 + aux_sym_1914 (V.p x)) ^ (n + 1) ≤
        P ^ (n + 1) * Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x) := by
      rw [← mul_pow]
      calc _ ≤ (P * Real.exp (c * α x)) ^ (n + 1) := pow_le_pow_left₀ (by positivity) (h_step_12109 x hx) _
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    set S := (‖σ x‖ ^ (2 * c)) ^ (n + 1) with h_step_38171
    have hS : 0 ≤ S := by positivity
    by_cases aux_sym_6647 : t * S * ‖F x‖ ^ 2 * Real.exp (-φ₁ x) = 0
    · rw [aux_sym_6647, ENNReal.ofReal_zero]; exact zero_le
    have ht' : 0 < t := by
      rcases ht.eq_or_lt with h | h
      · exact absurd (by rw [← h]; ring) aux_sym_6647
      · exact h
    have hP' : 0 < P := by
      rcases hP.eq_or_lt with h | h
      · exfalso; apply aux_sym_6647
        have : S * (1 + aux_sym_1914 (V.p x)) ^ (n + 1) ≤ 0 := by
          simpa [← h, zero_pow (Nat.succ_ne_zero n)] using aux_sym_10215
        have hS0 : S = 0 := le_antisymm (nonpos_of_mul_nonpos_left this (by positivity)) hS
        rw [hS0]; ring
      · exact h
    have hK : 0 < t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by
      have := Real.rpow_pos_of_pos hA (k : ℝ)⁻¹
      positivity
    have hF : F x ≠ 0 := by
      intro h; apply aux_sym_6647; rw [h]; simp
    unfold aux_sym_2191.aux_decl_192
    set q := aux_sym_273 s x with h_step_4024
    have aux_sym_2439 : 0 ≤ q := by simp only [q, aux_sym_273, aux_sym_1914]; positivity
    rcases aux_sym_2439.eq_or_lt with hq | hq
    · rw [← hq, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by simpa using hk'),
        ENNReal.top_mul (by simp [ENNReal.ofReal_eq_zero, not_le]; positivity),
        ENNReal.mul_top (by simpa using hF), ENNReal.mul_top (by simpa [ENNReal.ofReal_eq_zero, not_le] using hK)]
      exact le_top
    rw [ENNReal.ofReal_rpow_of_pos hq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have aux_sym_4200 : Real.exp (-φ x) ≤ A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹) := by
      have h1 : q ^ (k : ℝ)⁻¹ ≤ A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
        calc q ^ (k : ℝ)⁻¹ ≤ (A * Real.exp (k * φ x)) ^ (k : ℝ)⁻¹ :=
              Real.rpow_le_rpow aux_sym_2439 (hs x hx) (by positivity)
          _ = A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
            rw [Real.mul_rpow hA.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2; field_simp
      have hu : 0 < q ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos hq _
      rw [Real.rpow_neg aux_sym_2439, ← div_eq_mul_inv, le_div_iff₀ hu]
      calc Real.exp (-φ x) * q ^ (k : ℝ)⁻¹ ≤ Real.exp (-φ x) * (A ^ (k : ℝ)⁻¹ * Real.exp (φ x)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = A ^ (k : ℝ)⁻¹ := by
          rw [mul_comm, mul_assoc, ← Real.exp_add]; simp
    have h_step_45187 : S * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x)) ≤ P ^ (n + 1) * ((1 + aux_sym_1914 (V.p x)) ^ (n + 1))⁻¹ := by
      have h_step_16365 : 0 < (1 + aux_sym_1914 (V.p x)) ^ (n + 1) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ h_step_16365, Real.exp_neg]
      calc S * (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ * (1 + aux_sym_1914 (V.p x)) ^ (n + 1)
            = S * (1 + aux_sym_1914 (V.p x)) ^ (n + 1) * (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ := by ring
        _ ≤ P ^ (n + 1) * Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x) *
              (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ :=
            mul_le_mul_of_nonneg_right aux_sym_10215 (by positivity)
        _ = P ^ (n + 1) := by field_simp
    rw [hφ₁, neg_add, Real.exp_add]
    have hA' : 0 ≤ A ^ (k : ℝ)⁻¹ := by positivity
    calc t * S * ‖F x‖ ^ 2 * (Real.exp (-φ x) * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x)))
          = t * ‖F x‖ ^ 2 * (S * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x))) * Real.exp (-φ x) := by ring
      _ ≤ t * ‖F x‖ ^ 2 * (P ^ (n + 1) * ((1 + aux_sym_1914 (V.p x)) ^ (n + 1))⁻¹) *
            (A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹)) := by
          gcongr
      _ = _ := by ring
  unfold aux_sym_2191.aux_sym_127
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => aux_sym_2202 x x.2.1

private theorem complex_dist_le_of_continuous_lem (bound : complexContinuousDistDef_4) {U : aux_sym_2191 X n} {T : AuxNs444 X n} {φ : X → ℝ}
    (hU : U.auxDef_10289) (hT : T.AuxNs6217 U) (hφ : ContinuousOn φ U.Ω) (hP : T.aux_sym_72 φ) :
    ∃ C ≥ (0 : ℝ), ∀ (g : X → ℂ) (M : ℝ≥0), U.aux_sym_8435 g →
      U.aux_sym_127 (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) ≤ M →
      ∀ x ∈ T.V.Ω, T.V.p x ∈ ball T.c T.r → T.ι (T.V.p x) = x →
        ‖g x‖ ^ 2 ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := by
  obtain ⟨C, aux_sym_9176, hC⟩ := bound n X U T φ hU hT hφ hP
  have hr : 0 < T.r := hT.2.1
  refine ⟨C / T.r ^ (2 * n), by positivity, ?_⟩
  intro g M hg h_step_42243 x hx hb hι
  have h_step_33080 : aux_decl_80 (T.V.p x) (fun _ => T.r) = ball (T.V.p x) T.r := by
    ext ζ
    simp only [aux_decl_80, mem_ofPred_eq, mem_ball, dist_eq_norm, pi_norm_lt_iff hr, Pi.sub_apply]
  have aux_sym_8159 : aux_decl_80 (T.V.p x) (fun _ => T.r) ⊆ ball T.c (2 * T.r) := by
    rw [h_step_33080]
    refine ball_subset_ball' ?_
    have := mem_ball.1 hb
    linarith
  have h_step_45126 := hT.2.2
  have h_step_16355 : (T.V.pull id).auxDef_2664 (aux_decl_80 (T.V.p x) (fun _ => T.r) ∩ T.aux_sym_94) T.ι := by
    refine ⟨?_, h_step_45126.2.1.mono inter_subset_right, fun ξ hξ => h_step_45126.2.2 ξ hξ.2⟩
    rw [h_step_33080]
    exact isOpen_ball.inter h_step_45126.1
  have key := hC X id 1 g M (T.V.p x) (fun _ => T.r) T.ι (aux_lem_19057 U) hg h_step_42243 (fun _ => hr)
    (aux_lem_9343 hT hx hb) aux_sym_8159 h_step_16355 (fun _ _ => rfl)
  rw [hι, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at key
  have hR : 0 < T.r ^ (2 * n) := by positivity
  calc ‖g x‖ ^ 2 = ‖g x‖ ^ 2 * T.r ^ (2 * n) / T.r ^ (2 * n) := by field_simp
    _ ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 / T.r ^ (2 * n) := div_le_div_of_nonneg_right key hR.le
    _ = C / T.r ^ (2 * n) * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := by ring

private theorem complex_norm_le_of_continuous_lem_2 (aux_sym_8186 : AuxNs263) (point : auxDef_8153) (common : measureComplexNhdsDef)
    (bound : complexContinuousDistDef_4) {d N c : ℕ} {U : aux_sym_2191 X n} {y : X → AuxStruct22 d} {κ : X → ℝ} {T : Fin N → AuxNs444 X n}
    {σ : Fin N → X → ℂ} {a : Fin N → Fin n → ℕ} (hU : U.auxDef_10289) (hA : aux_decl_856 U y κ T σ a c) {Λ : X → ℝ}
    (hc₁ : ContinuousOn (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) U.Ω)
    (hp₁ : ∀ γ, (T γ).aux_sym_72 (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x))
    (hc₂ : ContinuousOn (fun x => Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) U.Ω) :
    ∀ (k r : ℕ) (s : Fin r → X → ℂ), 0 < k → (∀ i, s i ∈ U.aux_decl_379 ((k : ℝ) • Λ)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω,
      (∀ γ, x₀ ∈ (T γ).V.Ω) → ∃ f, U.aux_sym_8435 f ∧
        (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x)) ∧
        aux_sym_273 s x₀ ^ (k : ℝ)⁻¹ * Real.exp (((c * (n + 2) : ℕ) : ℝ) * U.α x₀) ≤ ‖f x₀‖ ^ 2 := by
  intro k r s hk hs
  classical
  have hon : ∀ γ, (T γ).AuxNs6217 U := hA.covers.1
  have h_step_49534 : ∀ γ, U.auxDef_8378 (T γ).V (T γ).J := fun γ => (hon γ).1
  have hVU : ∀ γ, (T γ).V.Ω ⊆ U.Ω := fun γ x hx => by
    obtain ⟨h, -, h_step_54887, -⟩ := (h_step_49534 γ).2.2.1
    rw [h_step_54887] at hx
    exact hx.1
  obtain ⟨h_step_30039, -, h_step_39047⟩ := common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU h_step_49534
  have h_step_27229 : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} := h_step_39047 X id 1 (aux_lem_19057 U)
  obtain ⟨h_step_35571, h_step_24348⟩ := point n
  choose aux_sym_8737 hCs using fun i => (hs i).2.2
  choose aux_sym_7783 h_step_12434 using hA.aux_sym_889
  choose AuxStruct76 h_step_24630 using fun γ => hA.aux_sym_4197 γ
  choose aux_sym_8668 h_step_16956 using hA.jacobian
  choose h_step_3274 h_step_6060 h_step_1882 using fun γ => complex_dist_le_of_continuous_lem bound hU (hon γ) hc₁ (hp₁ γ)
  set A : ℝ := ∑ i, |aux_sym_8737 i| with h_step_53407
  have h_step_37854 : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  set M₀ : ℝ := ∑ γ, |h_step_35571| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n * |aux_sym_7783 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹
    with h_step_21830
  have h_step_7816 : 0 ≤ M₀ := Finset.sum_nonneg fun γ _ => by positivity
  set D : ℝ := ∑ γ, ∑ γ', h_step_3274 γ' * M₀ * |aux_sym_8668 γ γ'| with h_step_7547
  have hD : 0 ≤ D := Finset.sum_nonneg fun γ _ => Finset.sum_nonneg fun γ' _ =>
    mul_nonneg (mul_nonneg (h_step_6060 γ') h_step_7816) (abs_nonneg _)
  set H : ℝ := ∑ γ, |AuxStruct76 γ| with h_step_41540
  set K : ℝ := Real.exp (((c * (n + 2) : ℕ) : ℝ) * H) with h_step_23840
  refine ⟨K * D, fun x₀ hx₀ aux_sym_3246 => ?_⟩
  have aux_sym_2439 : 0 ≤ aux_sym_273 s x₀ := show 0 ≤ ∑ i, ‖s i x₀‖ ^ 2 from Finset.sum_nonneg fun i _ => by positivity
  rcases aux_sym_2439.eq_or_lt with hq | hq
  · refine ⟨0, fun O τ _ => by simp [Function.comp_def], fun x _ => ?_, ?_⟩
    · simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · rw [← hq, Real.zero_rpow (by positivity)]
      simp

  obtain ⟨γ, h_step_40687, h_step_55660⟩ := hA.covers.2 x₀ hx₀ aux_sym_3246
  have h_step_19223 : x₀ ∈ (T γ).V.Ω := aux_sym_3246 γ
  have h_step_36604 : (T γ).V.mvpolyEvalDef_9 := (h_step_49534 γ).1
  obtain ⟨-, -, -, hcov⟩ := aux_sym_8186.change n X U (T γ).V (T γ).J hU (h_step_49534 γ)
  obtain ⟨-, h_step_50921, -, -, h_step_43589⟩ := hcov X id 1 (aux_lem_19057 U)
  have h_step_2316 : ∀ f, U.aux_sym_8435 f → (T γ).V.aux_sym_8435 f := fun f hf => h_step_50921 f hf
  obtain ⟨F, hF, aux_sym_2568, -, h_step_48354⟩ := h_step_24348 X (T γ).V (Fin r) s (k : ℝ)⁻¹ h_step_36604
    (fun i => h_step_2316 _ (hs i).1) (by positivity) x₀ h_step_19223 hq
  set t : ℝ := aux_sym_273 s x₀ ^ (k : ℝ)⁻¹ with h_step_40009
  have ht : 0 ≤ t := by positivity
  set G : X → ℂ := fun x => ((Real.sqrt t : ℝ) : ℂ) * σ γ x ^ (c * (n + 1)) * F x with h_step_15761
  have h_step_10905 : (T γ).V.aux_sym_8435 (σ γ) := h_step_2316 _ (hA.aux_sym_5811 γ)
  have h_step_26920 : (T γ).V.aux_sym_8435 G := fun O τ hτ =>
    ((differentiableOn_const _).mul ((h_step_10905 O τ hτ).pow _)).mul (hF.1 O τ hτ)
  have h_step_7101 : ∀ x ∈ (T γ).V.Ω, aux_sym_273 s x ≤ A * Real.exp (k * Λ x) := by
    intro x hx
    show ∑ i, ‖s i x‖ ^ 2 ≤ _
    rw [h_step_53407, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (hCs i x (hVU γ hx)).trans ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  have hpV : ∀ x ∈ (T γ).V.Ω, ‖σ γ x‖ ^ (2 * c) * (1 + aux_sym_1914 ((T γ).V.p x)) ≤ |aux_sym_7783 γ| * Real.exp (c * U.α x) :=
    fun x hx => (h_step_12434 γ x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have h_step_31976 : (T γ).V.aux_sym_127 (fun x => ‖G x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x)))) ≤ ENNReal.ofReal M₀ := by
    have h_step_51935 : 0 < A := lt_of_le_of_ne h_step_37854 fun h0 => by
      have := h_step_7101 x₀ h_step_19223
      rw [← h0, zero_mul] at this
      linarith
    refine (complex_norm_le_lem_38 s (σ γ) F (Λ) _ U.α hk h_step_51935 (abs_nonneg _) ht (fun x => rfl) h_step_7101 hpV).trans ?_
    refine (mul_le_mul' le_rfl h_step_48354).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h_step_36865 : 1 + aux_sym_1914 ((T γ).V.p x₀) ≤ 1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2 := by
      have := norm_le_of_dist_lem h_step_40687
      linarith
    have aux_sym_8012 : t * aux_sym_273 s x₀ ^ (-(k : ℝ)⁻¹) = 1 := by
      rw [h_step_40009, Real.rpow_neg aux_sym_2439, mul_inv_cancel₀ (Real.rpow_pos_of_pos hq _).ne']
    calc t * |aux_sym_7783 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹ * (h_step_35571 * (1 + aux_sym_1914 ((T γ).V.p x₀)) ^ n * aux_sym_273 s x₀ ^ (-(k : ℝ)⁻¹))
        = (t * aux_sym_273 s x₀ ^ (-(k : ℝ)⁻¹)) * (h_step_35571 * (1 + aux_sym_1914 ((T γ).V.p x₀)) ^ n * |aux_sym_7783 γ| ^ (n + 1) *
          A ^ (k : ℝ)⁻¹) := by ring
      _ ≤ 1 * (|h_step_35571| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n * |aux_sym_7783 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹) := by
          rw [aux_sym_8012, one_mul, one_mul]
          have aux_sym_1930 : 0 ≤ aux_sym_1914 ((T γ).V.p x₀) := show 0 ≤ ∑ i, ‖(T γ).V.p x₀ i‖ ^ 2 from
            Finset.sum_nonneg fun i _ => by positivity
          have h1 : h_step_35571 * (1 + aux_sym_1914 ((T γ).V.p x₀)) ^ n ≤ |h_step_35571| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n :=
            mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by linarith) h_step_36865 n) (by positivity) (abs_nonneg _)
          have h2 : 0 ≤ |aux_sym_7783 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by positivity
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 h2
      _ ≤ M₀ := by
          rw [one_mul, h_step_21830]
          exact Finset.single_le_sum (f := fun γ => |h_step_35571| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n *
            |aux_sym_7783 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹) (fun γ _ => by positivity) (Finset.mem_univ γ)

  have h_step_43299 : ContinuousOn G (T γ).V.Ω := (aux_sym_8186.aux_sym_8886 n X (T γ).V h_step_36604).2.2.2.2.2.1 G h_step_26920
  have h_step_54436 : ContinuousOn (σ γ) (T γ).V.Ω := (aux_sym_8186.aux_sym_8886 n X (T γ).V h_step_36604).2.2.2.2.2.1 _ h_step_10905
  have h_step_4583 : G ∈ (T γ).V.aux_decl_76 (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) :=
    ⟨h_step_26920, fun x hx => by simp [h_step_15761, hF.2.1 x hx], lt_of_le_of_lt h_step_31976 ENNReal.ofReal_lt_top⟩
  obtain ⟨hadj, -, -, -⟩ := h_step_43589 _ hc₁
  obtain ⟨g, hg, h_step_47354⟩ := hadj G h_step_4583
  have h_step_52383 : U.aux_sym_127 (fun x => ‖g x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x)))) ≤
      ((Real.toNNReal M₀ : ℝ≥0) : ℝ≥0∞) := by
    refine le_trans (norm_exp_le_of_measure_lem_2 aux_sym_8186 hU (h_step_49534 γ) ?_ h_step_43299 (hc₁.mono (hVU γ)) h_step_47354) h_step_31976
    refine measure_mono_null (image_mono ?_) h_step_30039
    exact fun x hx => ⟨hx.1, γ, hx.2⟩
  set f₁ : X → ℂ := fun x => σ γ x ^ c * G x with h_step_13508
  have h_step_13840 : (T γ).V.aux_sym_8435 f₁ := fun O τ hτ => ((h_step_10905 O τ hτ).pow _).mul (h_step_26920 O τ hτ)
  have h_step_41948 : ContinuousOn f₁ (T γ).V.Ω := (h_step_54436.pow c).mul h_step_43299
  have h_step_1821 : ∀ x ∈ {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω},
      ‖f₁ x‖ ^ 2 ≤ D * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
    rintro x ⟨hxU, h_step_40016⟩
    obtain ⟨γ', hxb, h_step_26963⟩ := hA.covers.2 x hxU h_step_40016
    have aux_sym_8090 := h_step_1882 γ' g (Real.toNNReal M₀) hg.1 h_step_52383 x (h_step_40016 γ') hxb h_step_26963
    rw [Real.coe_toNNReal _ h_step_7816] at aux_sym_8090
    have hj := h_step_16956 γ γ' _ (aux_lem_9343 (hon γ') (h_step_40016 γ') hxb) x (h_step_40016 γ) h_step_26963.symm
    have aux_sym_5952 : 0 < ‖(T γ).J x‖ ^ 2 := by
      have := (h_step_49534 γ).2.2.2.2.2.1 x (h_step_40016 γ)
      positivity
    have hgx : g x = G x * (T γ).J x := h_step_47354 x (h_step_40016 γ)
    have key := aux_le_lem_7880 (S := ‖σ γ x‖ ^ (2 * c)) (G2 := ‖G x‖ ^ 2) (by positivity) aux_sym_5952
      (mul_nonneg (mul_nonneg (h_step_6060 γ') h_step_7816) (Real.exp_pos _).le)
      (by rw [hgx, norm_mul, mul_pow] at aux_sym_8090; exact aux_sym_8090) hj
    have h_step_8436 : ‖f₁ x‖ ^ 2 = ‖σ γ x‖ ^ (2 * c) * ‖G x‖ ^ 2 := by
      rw [h_step_13508, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm c 2]
    have h_step_12338 : h_step_3274 γ' * M₀ * |aux_sym_8668 γ γ'| ≤ D := by
      rw [h_step_7547]
      refine le_trans ?_ (Finset.single_le_sum (f := fun γ => ∑ γ', h_step_3274 γ' * M₀ * |aux_sym_8668 γ γ'|)
        (fun γ _ => Finset.sum_nonneg fun γ' _ => mul_nonneg (mul_nonneg (h_step_6060 γ') h_step_7816) (abs_nonneg _))
        (Finset.mem_univ γ))
      exact Finset.single_le_sum (f := fun γ' => h_step_3274 γ' * M₀ * |aux_sym_8668 γ γ'|)
        (fun γ' _ => mul_nonneg (mul_nonneg (h_step_6060 γ') h_step_7816) (abs_nonneg _)) (Finset.mem_univ γ')
    have aux_sym_4200 : Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) * Real.exp (c * U.α x) =
        Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h_step_8436]
    refine key.trans ?_
    calc h_step_3274 γ' * M₀ * Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) *
          (aux_sym_8668 γ γ' * Real.exp (c * U.α x))
        = (h_step_3274 γ' * M₀ * aux_sym_8668 γ γ') * (Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) *
          Real.exp (c * U.α x)) := by ring
      _ ≤ D * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
          rw [aux_sym_4200]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ h_step_12338) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (h_step_6060 γ') h_step_7816)

  have h_step_55478 := norm_exp_le_of_complex_lem_42 h_step_41948 (hc₂.mono (hVU γ)) (fun x hx => hx.2 γ) ((hVU γ).trans h_step_27229) h_step_1821
  have h_step_24956 : f₁ ∈ (T γ).V.aux_decl_379 (fun x => Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) :=
    ⟨h_step_13840, fun x hx => by simp [h_step_13508, h_step_15761, hF.2.1 x hx], D, h_step_55478⟩
  obtain ⟨-, hbdd, -, -⟩ := h_step_43589 _ hc₂
  obtain ⟨fU, hfU, h_step_48859⟩ := hbdd f₁ h_step_24956
  have h_step_3971 : ContinuousOn fU U.Ω := (aux_sym_8186.aux_sym_8886 n X U hU.1).2.2.2.2.2.1 fU hfU.1
  have h_step_22295 := norm_exp_le_of_complex_lem_42 h_step_3971 hc₂ (fun x hx => hx.1) h_step_27229 fun x hx => by
    rw [h_step_48859 (hx.2 γ)]
    exact h_step_1821 x hx
  have hK : 0 ≤ K := (Real.exp_pos _).le
  refine ⟨fun x => ((Real.sqrt K : ℝ) : ℂ) * fU x, fun O τ hτ => (differentiableOn_const _).mul (hfU.1 O τ hτ),
    fun x hx => ?_, ?_⟩
  · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hK, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h_step_22295 x hx) hK
  · have h_step_28337 := aux_lem_9343 (hon γ) h_step_19223 h_step_40687
    obtain ⟨h_step_41279, hH⟩ := h_step_24630 γ _ h_step_28337
    simp only [Function.comp_apply, h_step_55660] at h_step_41279 hH
    have h_step_789 : |U.α x₀ - Real.log (‖σ γ x₀‖ ^ 2)| ≤ H := hH.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun γ => |AuxStruct76 γ|) (fun γ _ => abs_nonneg _) (Finset.mem_univ γ)))
    have aux_sym_1515 : ‖fU x₀‖ ^ 2 = t * ‖σ γ x₀‖ ^ (2 * (c * (n + 2))) := by
      rw [h_step_48859 h_step_19223, h_step_13508, h_step_15761]
      simp only [aux_sym_2568, mul_one, norm_mul, norm_pow, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht]
      ring
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hK, aux_sym_1515]
    exact norm_exp_le_of_complex_lem_24 h_step_41279 h_step_789 ht

theorem aux_lem_27701 : auxDef_7902 := by
  intro h principal n d N c X _ U y κ T σ a hU hy hA Λ hΛ hP
  have aux_sym_8186 := h.aux_sym_8186
  have mod := aux_sym_8186.aux_sym_11016 n X U hU.1
  have hα : U.AuxNs670 U.α := mod.2.2.2.2.2.2.1
  have h_step_6903 : ∀ m : ℕ, U.AuxNs627 (fun x => Λ x + (m : ℝ) * U.α x) := by
    intro m
    have : (fun x => Λ x + (m : ℝ) * U.α x) = Λ + (m : ℝ) • U.α := by
      funext x
      simp [smul_eq_mul]
    rw [this]
    exact add_mem hΛ (Submodule.smul_mem _ _ (Submodule.subset_span hα))
  have hcont : ∀ m : ℕ, ContinuousOn (fun x => Λ x + (m : ℝ) * U.α x) U.Ω :=
    fun m => (mod.2.2.2.2.2.2.2.2 _ (h_step_6903 m)).1
  have hPα : ∀ γ, (T γ).aux_sym_72 U.α := by
    intro γ
    obtain ⟨hch, -, h_step_16355⟩ := hA.covers.1 γ
    refine ⟨σ γ ∘ (T γ).ι, ?_, hA.aux_sym_4197 γ⟩
    exact ((aux_sym_8186.change n X U (T γ).V (T γ).J hU hch).2.2.2 X id 1 (aux_lem_19057 U)).2.1 _ (hA.aux_sym_5811 γ) _ _ h_step_16355
  have h_step_16802 : ∀ (m : ℕ) γ, (T γ).aux_sym_72 (fun x => Λ x + (m : ℝ) * U.α x) := by
    intro m γ
    have := ((principal n X U Λ U.α).2.1 (T γ) (m : ℤ)).2 (hP γ) (hPα γ)
    convert this using 2 with x
  intro k r s hk hs
  obtain ⟨C, hC⟩ := complex_norm_le_of_continuous_lem_2 aux_sym_8186 h.point h.common h.aux_sym_8886 hU hA (hcont _) (h_step_16802 _ ·)
    (hcont _) k r s hk hs
  refine ⟨C, fun x₀ hx₀ => ?_⟩
  have hon : ∀ γ, (T γ).AuxNs6217 U := hA.covers.1
  obtain ⟨-, -, h_step_39047⟩ := h.common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hon γ).1
  have h_step_27229 : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} := h_step_39047 X id 1 (aux_lem_19057 U)
  have aux_sym_9897 : ∀ i, ContinuousOn (s i) U.Ω := fun i => (aux_sym_8186.aux_sym_8886 n X U hU.1).2.2.2.2.2.1 _ (hs i).1
  have h_step_49721 : ContinuousOn U.α U.Ω := (mod.2.2.2.2.2.2.2.2 _ (Submodule.subset_span hα)).1
  have hsq : ContinuousOn (aux_sym_273 s) U.Ω := by
    show ContinuousOn (fun x => ∑ i, ‖s i x‖ ^ 2) U.Ω
    exact continuousOn_finsetSum _ fun i _ => ((aux_sym_9897 i).norm.pow 2)
  have hG : ContinuousOn (fun x => aux_sym_273 s x ^ (k : ℝ)⁻¹ * Real.exp (((c * (n + 2) : ℕ) : ℝ) * U.α x)) U.Ω :=
    (hsq.rpow_const fun _ _ => Or.inr (by positivity)).mul (continuousOn_const.mul h_step_49721).rexp
  exact h.limit n X U _ _ _ C hU.1 (h_step_6903 _) hG (fun x hx => hx.1) (fun x hx => hC x hx.1 hx.2) x₀
    ⟨hx₀, h_step_27229 hx₀⟩

end aux_sym_5167.aux_sym_7962.Cone
