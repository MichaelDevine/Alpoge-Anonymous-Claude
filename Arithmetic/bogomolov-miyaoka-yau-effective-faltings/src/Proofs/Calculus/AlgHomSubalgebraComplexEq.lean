import Proofs.Derivation.DerivationSubalgebraComplex
import Proofs.Galois.GaloisMvpolyRingHom2

noncomputable section

open Set Metric

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_279
open AuxNs5459 (AuxStruct22 aux_sym_1914 AuxNs4911)

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {R : Subalgebra k K}

private lemma aux_sym_6400 (φ : aux_sym_7939 R) {s : K} (h : s ∈ R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ := by
  simp [aux_sym_7939.val, h]

private lemma aux_lem_585 (φ : aux_sym_7939 R) {s t : K} (hs : s ∈ R) (ht : t ∈ R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  rw [aux_sym_6400 φ hs, aux_sym_6400 φ ht, aux_sym_6400 φ (mul_mem hs ht), ← map_mul]
  rfl

private lemma aux_lem_319 (φ : aux_sym_7939 R) : φ.val (1 : K) = 1 := by
  rw [aux_sym_6400 φ (one_mem R), ← map_one (show R →ₐ[k] ℂ from φ)]
  rfl

private lemma aux_sym_290 (φ : aux_sym_7939 R) : φ.val (0 : K) = 0 := by
  rw [aux_sym_6400 φ (zero_mem R), ← map_zero (show R →ₐ[k] ℂ from φ)]
  rfl

private lemma aux_lem_531 (φ : aux_sym_7939 R) {s : K} (hs : s ∈ R) (e : ℕ) : φ.val (s ^ e) = φ.val s ^ e := by
  induction e with
  | zero => simp [aux_lem_319]
  | succ e ih => rw [pow_succ, aux_lem_585 φ (pow_mem hs e) hs, ih, pow_succ]

private lemma aux_lem_14696 (φ : aux_sym_7939 R) {ι : Type} (t : Finset ι) (f : ι → K) (h : ∀ i, f i ∈ R) :
    φ.val (∏ i ∈ t, f i) = ∏ i ∈ t, φ.val (f i) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · simp [aux_lem_319]
  · intro j t hj ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, aux_lem_585 φ (h j) (prod_mem fun i _ => h i), ih]

private lemma aux_eq_lem_14108 (φ : aux_sym_7939 R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) :
    φ.val s * φ.val s⁻¹ = 1 := by
  rw [← aux_lem_585 φ hs hs', mul_inv_cancel₀ h0, aux_lem_319]

private lemma aux_lem_253 (φ : aux_sym_7939 R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 :=
  left_ne_zero_of_mul_eq_one (aux_eq_lem_14108 φ hs hs' h0)

private lemma aux_sym_63 (φ : aux_sym_7939 R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) : φ.val s⁻¹ = (φ.val s)⁻¹ := by
  rcases eq_or_ne s 0 with rfl | h0
  · simp [aux_sym_290]
  · exact (inv_eq_of_mul_eq_one_right (aux_eq_lem_14108 φ hs hs' h0)).symm

private lemma aux_sym_380 (s : K) : Continuous fun φ : aux_sym_7939 R => φ.val s :=
  show Continuous ((fun f : K → ℂ => f s) ∘ fun φ : aux_sym_7939 R => fun s => φ.val s) from
    (continuous_apply s).comp continuous_induced_dom

private lemma aux_sym_6697 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma continuous_lem_135 {ι : Type} [Fintype ι] (w : ι → K) :
    Continuous fun φ : aux_sym_7939 R => aux_sym_1914 (φ.aux_sym_317 w) :=
  continuous_finsetSum _ fun i _ => ((aux_sym_380 (w i)).norm.pow 2)

private lemma aux_lt_lem_411 (φ : aux_sym_7939 R) {ι : Type} [Fintype ι] {w : ι → K}
    (hw : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) : 0 < aux_sym_1914 (φ.aux_sym_317 w) := by
  obtain ⟨j, h1, h2, h3⟩ := hw
  have hj : 0 < ‖φ.val (w j)‖ ^ 2 := pow_pos (norm_pos_iff.2 (aux_lem_253 φ h1 h2 h3)) 2
  exact hj.trans_le (Finset.single_le_sum (f := fun i => ‖φ.val (w i)‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j))

private lemma continuous_log_lem_3 {ι : Type} [Fintype ι] {w : ι → K}
    (hw : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) : Continuous fun φ : aux_sym_7939 R => Real.log (aux_sym_1914 (φ.aux_sym_317 w)) :=
  (continuous_lem_135 w).log fun φ => (aux_lt_lem_411 φ hw).ne'

private lemma log_lem_45 {n : ℕ} {U : aux_sym_2191 (aux_sym_7939 R) n} (aux_sym_3024 : ∀ s ∈ R, U.AuxNs3221 (aux_sym_7939.val s)) {r : ℕ}
    {w : Fin r → K} (hw : ∀ j, w j ∈ R) (h : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) :
    U.AuxNs670 fun φ => Real.log (aux_sym_1914 (φ.aux_sym_317 w)) :=
  ⟨r, fun j => aux_sym_7939.val (w j), fun j => aux_sym_3024 _ (hw j), fun x _ => ⟨aux_lt_lem_411 x h, rfl⟩⟩

omit [Algebra k ℂ] in
private lemma prod_mem_of_finset_lem_7 {ι : Type} (t : Finset ι) (f : ι → K) (h : ∀ i, (f i)⁻¹ ∈ R) :
    (∏ i ∈ t, f i)⁻¹ ∈ R := by
  rw [← Finset.prod_inv_distrib]
  exact prod_mem fun i _ => h i

section Disc
variable {X : Type} {n : ℕ}

private lemma of_complex_norm_lem_31 {T : AuxNs444 X n} {φ : X → ℝ} {l l' : AuxStruct22 n → ℂ} (h : T.AuxNs202 φ l)
    (h' : ∃ C, ∀ ζ ∈ T.aux_sym_94, l' ζ ≠ 0 ∧ |Real.log (‖l ζ‖ ^ 2) - Real.log (‖l' ζ‖ ^ 2)| ≤ C) : T.AuxNs202 φ l' := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + C', fun ζ hζ => ⟨(hC' ζ hζ).1, ?_⟩⟩
  have h1 := (hC ζ hζ).2
  have h2 := (hC' ζ hζ).2
  calc |φ (T.ι ζ) - Real.log (‖l' ζ‖ ^ 2)|
      = |(φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)) + (Real.log (‖l ζ‖ ^ 2) - Real.log (‖l' ζ‖ ^ 2))| := by
        congr 1; ring
    _ ≤ C + C' := (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma of_complex_lem_119 {T : AuxNs444 X n} {φ : X → ℝ} {l l' : AuxStruct22 n → ℂ} (h : T.AuxNs202 φ l)
    (h' : EqOn l l' T.aux_sym_94) : T.AuxNs202 φ l' := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun ζ hζ => by rw [← h' hζ]; exact hC ζ hζ⟩

private lemma aux_lem_6993 [TopologicalSpace X] {U : aux_sym_2191 X n} {f g : X → ℝ} (h : U.Le f g) {t : ℝ} (ht : 0 ≤ t) :
    U.Le (t • f) (t • g) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨t * C, fun x hx => by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [hC x hx]⟩

end Disc

section Atlas
variable {n d : ℕ} {y : Fin d → K} (A : AuxStruct20 k y n)

omit [Algebra k ℂ] in
private lemma aux_mem_lem_1718 (b : Fin A.N) (i : Fin n) : A.z b i ∈ A.ring b := ((A.aux_sym_7565 b).2.mem i).1

omit [Algebra k ℂ] in
private lemma aux_ne_zero_lem_125 (b : Fin A.N) (i : Fin n) : A.z b i ≠ 0 := ((A.aux_sym_7565 b).2.mem i).2

omit [Algebra k ℂ] in
private lemma aux_lem_21301 (hA : A.AuxNs1035 R) (b : Fin A.N) : A.ring b ≤ R := by
  show Algebra.adjoin k _ ≤ R
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simp only [SetLike.mem_coe, div_eq_mul_inv]
  exact mul_mem (hA.1 i) (hA.2.2 b).1

omit [Algebra k ℂ] in
private lemma aux_mem_lem_1810 (hA : A.AuxNs1035 R) (b : Fin A.N) (i : Fin n) : A.z b i ∈ R := aux_lem_21301 A hA b (aux_mem_lem_1718 A b i)

omit [Algebra k ℂ] in
private lemma aux_mem_lem_2110 (hA : A.AuxNs1035 R) (b : Fin A.N) (i : Fin n) : (A.z b i)⁻¹ ∈ R := (hA.2.2 b).2.2.2 i

variable {U : aux_sym_2191 (aux_sym_7939 R) n} {b : Fin A.N} {T : AuxNs444 (aux_sym_7939 R) n}

private lemma aux_eq_lem_8579 (hT : A.AuxNs2932 b T) (h_step_23016 : T.AuxNs6217 U) {ζ : AuxStruct22 n} (hζ : ζ ∈ T.aux_sym_94) (i : Fin n) :
    (T.ι ζ).val (A.z b i) = ζ i := by
  have h1 := h_step_23016.2.2.2.2 ζ hζ
  have h2 := (hT.1 _ h1.1).1
  rw [h1.2] at h2
  exact (congrFun h2 i).symm

private lemma aux_eq_lem_4450 (hA : A.AuxNs1035 R) (hT : A.AuxNs2932 b T) (h_step_23016 : T.AuxNs6217 U) {ζ : AuxStruct22 n} (hζ : ζ ∈ T.aux_sym_94)
    (e : Fin n → ℕ) : (T.ι ζ).val (AuxNs225 e (A.z b)) = AuxNs225 e ζ := by
  unfold AuxNs225
  rw [aux_lem_14696 _ _ _ (aux_mem_lem_1810 A hA b)]
  exact Finset.prod_congr rfl fun i _ => aux_eq_lem_8579 A hT h_step_23016 hζ i

private lemma aux_eq_lem_6335 (hA : A.AuxNs1035 R) (hT : A.AuxNs2932 b T) (h_step_23016 : T.AuxNs6217 U) {ζ : AuxStruct22 n} (hζ : ζ ∈ T.aux_sym_94)
    (e : Fin n → ℕ) : (T.ι ζ).val (∏ i, A.z b i ^ e i) = ∏ i, ζ i ^ e i := by
  rw [aux_lem_14696 _ _ _ fun i => pow_mem (aux_mem_lem_1810 A hA b i) _]
  exact Finset.prod_congr rfl fun i _ => by rw [aux_lem_531 _ (aux_mem_lem_1810 A hA b i), aux_eq_lem_8579 A hT h_step_23016 hζ i]

private lemma aux_lem_12170 (hT : A.AuxNs2932 b T) {u u' : K} (hu : u ∈ A.ring b) (hu' : u' ∈ A.ring b)
    (h : u * u' = 1) : ∃ C, ∀ ζ ∈ T.aux_sym_94, (T.ι ζ).val u' ≠ 0 ∧ |Real.log (‖(T.ι ζ).val u'‖ ^ 2)| ≤ C := by
  obtain ⟨Φ, hΦ, -, hι⟩ := hT.2
  have hK : IsCompact (closedBall T.c (2 * T.r)) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((aux_sym_380 u').comp_continuousOn hΦ)
  obtain ⟨M', hM'⟩ := hK.exists_bound_of_continuousOn ((aux_sym_380 u).comp_continuousOn hΦ)
  refine ⟨2 * (|Real.log M| + |Real.log M'|), fun ζ hζ => ?_⟩
  have hb : ζ ∈ closedBall T.c (2 * T.r) := ball_subset_closedBall hζ.1
  have aux_sym_8200 : (Φ ζ).val u * (Φ ζ).val u' = 1 := by
    rw [← aux_lem_585 (Φ ζ) hu hu', h, aux_lem_319]
  rw [hι ζ hζ u' hu']
  have hx : (Φ ζ).val u' ≠ 0 := right_ne_zero_of_mul_eq_one aux_sym_8200
  have hy : (Φ ζ).val u ≠ 0 := left_ne_zero_of_mul_eq_one aux_sym_8200
  refine ⟨hx, ?_⟩
  have h_step_42628 : ‖(Φ ζ).val u'‖ ≤ M := hM ζ hb
  have h_step_9341 : ‖(Φ ζ).val u‖ ≤ M' := hM' ζ hb
  have hxy : ‖(Φ ζ).val u‖ * ‖(Φ ζ).val u'‖ = 1 := by rw [← norm_mul, aux_sym_8200, norm_one]
  have hx0 : 0 < ‖(Φ ζ).val u'‖ := norm_pos_iff.2 hx
  have hy0 : 0 < ‖(Φ ζ).val u‖ := norm_pos_iff.2 hy
  have h1 : Real.log ‖(Φ ζ).val u'‖ ≤ |Real.log M| := (Real.log_le_log hx0 h_step_42628).trans (le_abs_self _)
  have hs : Real.log ‖(Φ ζ).val u‖ + Real.log ‖(Φ ζ).val u'‖ = 0 := by
    rw [← Real.log_mul hy0.ne' hx0.ne', hxy, Real.log_one]
  have h2 : Real.log ‖(Φ ζ).val u‖ ≤ |Real.log M'| := (Real.log_le_log hy0 h_step_9341).trans (le_abs_self _)
  rw [Real.log_pow, abs_le]
  push_cast
  constructor <;> linarith [abs_nonneg (Real.log M), abs_nonneg (Real.log M')]

end Atlas


theorem aux_lem_23302 : auxDef_1298 := by
  intro G aux_sym_5374 h_step_31639 k K _ _ _ _ n c P A a l R U h_step_34073 h_step_3722 aux_sym_5417 hlead h_step_17833 hR h_step_38824 hm
  have hy : Function.Injective (![0, 1] : Fin (0 + 2) → K) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨N, b, T, hcov, hdisc⟩ := G.aux_sym_2006 k K n 0 c ![0, 1] A R U hy rfl (by simp) h_step_3722 h_step_17833 h_step_38824
  obtain ⟨h_step_36678, h_step_41585⟩ := G.aux_sym_8105 k K n 0 c ![0, 1] A R U hy rfl (by simp) h_step_3722 h_step_17833 h_step_38824
  have hat := h_step_41585 N b T hcov hdisc
  obtain ⟨h_step_45800, h_step_54001⟩ := h_step_31639 k K n c A R U h_step_3722 h_step_17833 h_step_38824
  have hw : ∀ i j, P.w i j ∈ R := fun i j => (hR i j).1
  have hwi : ∀ i j, (P.w i j)⁻¹ ∈ R := fun i j => (hR i j).2
  obtain ⟨b₀, -⟩ := h_step_3722.1 ⊤ fun _ => ValuationSubring.mem_top _
  have aux_sym_8036 : ∀ i, ∃ j, P.w i j ∈ R ∧ (P.w i j)⁻¹ ∈ R ∧ P.w i j ≠ 0 :=
    fun i => ⟨l b₀ i, hw _ _, hwi _ _, ((h_step_34073 b₀).1 i).1⟩
  have h_step_31574 : ∀ i, U.AuxNs670 (P.aux_decl_202 i) := fun i => log_lem_45 h_step_38824.aux_sym_11016 (hw i) (aux_sym_8036 i)
  have hcons : ∀ j, (Fin.cons 1 (P.w 4) : Fin (P.len + 1) → K) j ∈ R := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simpa using hw 4 j
  have h_step_35859 : (P.aux_sym_7269 : aux_sym_7939 R → ℝ) =
      fun φ => Real.log (aux_sym_1914 (φ.aux_sym_317 (Fin.cons 1 (P.w 4) : Fin (P.len + 1) → K))) := by
    funext φ
    simp only [AuxNs28.aux_sym_7269, aux_sym_1914, aux_sym_7939.aux_sym_317, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, aux_lem_319, norm_one,
      one_pow]
  have h_step_36237 : U.AuxNs670 P.aux_sym_7269 := by
    rw [h_step_35859]
    exact log_lem_45 h_step_38824.aux_sym_11016 hcons ⟨0, by simp, by simp, by simp⟩
  set ω : Fin A.N → K := fun b => P.w 0 (l b 0) / P.w 1 (l b 1) with hω
  have h_step_28782 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R := fun b =>
    ⟨by simpa only [hω, div_eq_mul_inv] using mul_mem (hw 0 (l b 0)) (hwi 1 (l b 1)),
      by
        show (P.w 0 (l b 0) / P.w 1 (l b 1))⁻¹ ∈ R
        rw [inv_div, div_eq_mul_inv]
        exact mul_mem (hw 1 (l b 1)) (hwi 0 (l b 0))⟩
  have h_step_45549 : ∀ b, Cone.auxDef_8304 A a b ∈ R ∧ (Cone.auxDef_8304 A a b)⁻¹ ∈ R := fun b => by
    have aux_sym_6589 := (h_step_17833.2.2 b).2.1
    have h_step_41242 := (h_step_17833.2.2 b).2.2.1
    have hwl : AuxNs225 (a b) (A.z b) ∈ R := by
      unfold AuxNs225
      exact prod_mem fun i _ => aux_mem_lem_1810 A h_step_17833 b i
    have h_step_36204 : (AuxNs225 (a b) (A.z b))⁻¹ ∈ R := by
      unfold AuxNs225
      exact prod_mem_of_finset_lem_7 _ _ fun i => aux_mem_lem_2110 A h_step_17833 b i
    simp only [Cone.auxDef_8304, div_eq_mul_inv, mul_inv, inv_inv]
    exact ⟨mul_mem aux_sym_6589 h_step_36204, mul_mem h_step_41242 hwl⟩
  obtain ⟨h_step_52155, h_step_42210⟩ := h_step_45800 ω hlead h_step_28782
  obtain ⟨h_step_45624, h_step_26261⟩ := h_step_45800 _ aux_sym_5417 h_step_45549
  have h_step_23016 : ∀ γ, (T γ).AuxNs6217 U := hcov.1
  have hdiff : ∀ γ, ∀ s ∈ R, DifferentiableOn ℂ (aux_sym_7939.val s ∘ (T γ).ι) (T γ).aux_sym_94 :=
    fun γ => (h_step_54001 (b γ) (T γ) (hdisc γ) (h_step_23016 γ)).1
  have aux_sym_9871 : ∀ γ (i : Fin 5), (T γ).AuxNs202 (P.aux_decl_202 i) (aux_sym_7939.val (P.w i (l (b γ) i)) ∘ (T γ).ι) := fun γ i =>
    (h_step_54001 (b γ) (T γ) (hdisc γ) (h_step_23016 γ)).2 _ (P.w i) _ ((h_step_34073 (b γ)).1 i).1 (hw _ _) (hwi _ _)
      ((h_step_34073 (b γ)).1 i).2
      ⟨l (b γ) i, by rw [div_self ((h_step_34073 (b γ)).1 i).1]; exact one_mem _, ((h_step_34073 (b γ)).1 i).1⟩
  have h_step_18716 : ∀ γ, (T γ).AuxNs202 (P.aux_decl_202 0 - P.aux_decl_202 1) (aux_sym_7939.val (ω (b γ)) ∘ (T γ).ι) := fun γ => by
    have aux_sym_3145 := (aux_sym_5374 n (aux_sym_7939 R) U (P.aux_decl_202 0) (P.aux_decl_202 1)).1 (T γ) _ _ (-1) (aux_sym_9871 γ 0) (aux_sym_9871 γ 1)
    have he : (P.aux_decl_202 0 - P.aux_decl_202 1 : aux_sym_7939 R → ℝ) = P.aux_decl_202 0 + ((-1 : ℤ) : ℝ) • P.aux_decl_202 1 := by
      funext φ
      simp [sub_eq_add_neg]
    rw [he]
    refine of_complex_lem_119 aux_sym_3145 fun ζ _ => ?_
    simp only [Function.comp_apply, zpow_neg_one, hω]
    rw [div_eq_mul_inv, aux_lem_585 _ (hw _ _) (hwi _ _), aux_sym_63 _ (hw _ _) (hwi _ _)]
  have hκ : ∀ γ, (T γ).AuxNs202 (aux_decl_386 A U c (Cone.auxDef_8304 A a))
      fun ζ => (T γ).J ((T γ).ι ζ) / AuxNs225 (a (b γ)) ζ := fun γ => by
    refine of_complex_lem_119 (h_step_26261 (b γ) (T γ) (hdisc γ) (h_step_23016 γ)) fun ζ hζ => ?_
    have h_step_16355 := (h_step_23016 γ).2.2.2.2 ζ hζ
    have aux_sym_6589 := (h_step_17833.2.2 (b γ)).2.1
    have hwl : AuxNs225 (a (b γ)) (A.z (b γ)) ∈ R := by
      unfold AuxNs225
      exact prod_mem fun i _ => aux_mem_lem_1810 A h_step_17833 (b γ) i
    have h_step_36204 : (AuxNs225 (a (b γ)) (A.z (b γ)))⁻¹ ∈ R := by
      unfold AuxNs225
      exact prod_mem_of_finset_lem_7 _ _ fun i => aux_mem_lem_2110 A h_step_17833 (b γ) i
    simp only [Function.comp_apply, Cone.auxDef_8304]
    rw [((hdisc γ).1 _ h_step_16355.1).2, div_eq_mul_inv, aux_lem_585 _ aux_sym_6589 h_step_36204, aux_sym_63 _ hwl h_step_36204,
      aux_eq_lem_4450 A h_step_17833 (hdisc γ) (h_step_23016 γ) hζ, div_eq_mul_inv]
  have hθ : ∀ γ, (T γ).AuxNs202 P.θ fun ζ => (∏ i, ζ i ^ a (b γ) i)⁻¹ := fun γ => by
    have F := h_step_34073 (b γ)
    have h23 := (aux_sym_5374 n (aux_sym_7939 R) U (P.aux_decl_202 2) (P.aux_decl_202 3)).1 (T γ) _ _ (-1) (aux_sym_9871 γ 2) (aux_sym_9871 γ 3)
    have he : (P.θ : aux_sym_7939 R → ℝ) = P.aux_decl_202 2 + ((-1 : ℤ) : ℝ) • P.aux_decl_202 3 := by
      funext φ
      simp [AuxNs28.θ, sub_eq_add_neg]
    rw [he]
    refine of_complex_norm_lem_31 h23 ?_
    have hx2 := (F.1 2).1
    have hx3 := (F.1 3).1
    have hp0 : ∏ i, A.z (b γ) i ^ a (b γ) i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (aux_ne_zero_lem_125 A (b γ) i)
    have aux_sym_2439 : P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2) ≠ 0 := div_ne_zero hx3 hx2
    obtain ⟨C, hC⟩ := aux_lem_12170 A (hdisc γ) F.2.2.1 F.2.2.2 (by
      rw [div_mul_div_comm, mul_comm (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2)), div_self (mul_ne_zero hp0 aux_sym_2439)])
    refine ⟨C, fun ζ hζ => ?_⟩
    obtain ⟨hne', h_step_47345⟩ := hC ζ hζ
    have h_step_40546 : ∏ i, A.z (b γ) i ^ a (b γ) i ∈ R := prod_mem fun i _ => pow_mem (aux_mem_lem_1810 A h_step_17833 (b γ) i) _
    have hmono := aux_eq_lem_6335 A h_step_17833 (hdisc γ) (h_step_23016 γ) hζ (a (b γ))
    have hpz : ∏ i, ζ i ^ a (b γ) i ≠ 0 := by
      rw [← hmono]
      refine aux_lem_253 _ h_step_40546 ?_ hp0
      rw [← Finset.prod_inv_distrib]
      exact prod_mem fun i _ => by rw [← inv_pow]; exact pow_mem (aux_mem_lem_2110 A h_step_17833 (b γ) i) _
    have aux_sym_1515 : ((T γ).ι ζ).val ((∏ i, A.z (b γ) i ^ a (b γ) i) /
        (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2))) = (∏ i, ζ i ^ a (b γ) i) *
          (((T γ).ι ζ).val (P.w 2 (l (b γ) 2)) * (((T γ).ι ζ).val (P.w 3 (l (b γ) 3)))⁻¹) := by
      rw [div_eq_mul_inv, inv_div, div_eq_mul_inv, aux_lem_585 _ h_step_40546 (mul_mem (hw _ _) (hwi _ _)),
        aux_lem_585 _ (hw _ _) (hwi _ _), aux_sym_63 _ (hw _ _) (hwi _ _), hmono]
    have hl : (aux_sym_7939.val (P.w 2 (l (b γ) 2)) ∘ (T γ).ι) ζ * (aux_sym_7939.val (P.w 3 (l (b γ) 3)) ∘ (T γ).ι) ζ ^ (-1 : ℤ) =
        ((T γ).ι ζ).val ((∏ i, A.z (b γ) i ^ a (b γ) i) / (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2))) *
          (∏ i, ζ i ^ a (b γ) i)⁻¹ := by
      rw [aux_sym_1515, zpow_neg_one]
      simp only [Function.comp_apply]
      field_simp
    refine ⟨inv_ne_zero hpz, ?_⟩
    rw [hl, norm_mul, mul_pow, Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 hne'))
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (inv_ne_zero hpz))), add_sub_cancel_right]
    exact h_step_47345
  have hα : Continuous U.α := by
    have he : (U.α : aux_sym_7939 R → ℝ) = fun φ => Real.log (1 + aux_sym_1914 (φ.aux_sym_317 A.auxDef_261)) := by
      funext φ
      simp only [aux_sym_2191.α, h_step_38824.proj]
    rw [he]
    exact (continuous_const.add (continuous_lem_135 _)).log fun φ =>
      (add_pos_of_pos_of_nonneg one_pos (aux_sym_6697 _)).ne'
  have h_step_27705 : Continuous (aux_decl_386 A U c ω) := by
    have hs : ∃ β, A.σ β ^ c * ω β ∈ R ∧ (A.σ β ^ c * ω β)⁻¹ ∈ R ∧ A.σ β ^ c * ω β ≠ 0 :=
      ⟨b₀, mul_mem (pow_mem (h_step_17833.1 _) c) (h_step_28782 b₀).1,
        by rw [mul_inv, ← inv_pow]; exact mul_mem (pow_mem (h_step_17833.2.2 b₀).1 c) (h_step_28782 b₀).2,
        mul_ne_zero (pow_ne_zero _ (A.ne b₀)) (hlead b₀).1⟩
    exact (continuous_log_lem_3 hs).sub (continuous_const.mul hα)
  have h_step_42035 : Continuous (P.aux_decl_202 0 - P.aux_decl_202 1 : aux_sym_7939 R → ℝ) :=
    (continuous_log_lem_3 (aux_sym_8036 0)).sub (continuous_log_lem_3 (aux_sym_8036 1))
  have h_step_22516 : U.Le (aux_decl_386 A U c ω) (P.aux_decl_202 0 - P.aux_decl_202 1) :=
    (aux_sym_5374 n (aux_sym_7939 R) U _ _).2.2.1 N T h_step_38824.aux_sym_645 hcov h_step_27705.continuousOn h_step_42035.continuousOn
      fun γ => ⟨_, h_step_42210 (b γ) (T γ) (hdisc γ) (h_step_23016 γ), h_step_18716 γ⟩
  have h_step_22545 : U.Le (P.aux_decl_202 0 - P.aux_decl_202 1) (aux_decl_386 A U c ω) :=
    (aux_sym_5374 n (aux_sym_7939 R) U _ _).2.2.1 N T h_step_38824.aux_sym_645 hcov h_step_42035.continuousOn h_step_27705.continuousOn
      fun γ => ⟨_, h_step_18716 γ, h_step_42210 (b γ) (T γ) (hdisc γ) (h_step_23016 γ)⟩
  have h_step_31453 : (P.m : ℝ) • ((P.m : ℝ)⁻¹ • aux_decl_386 A U c ω) = aux_decl_386 A U c ω := by
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul]
  have hdom : ∀ j, AuxNs4911 k (P.w 2) (P.w 3 j) := fun j O hO => by
    obtain ⟨β, hβ⟩ := h_step_3722.1 O hO
    have F := h_step_34073 β
    have hx2 := (F.1 2).1
    have hx3 := (F.1 3).1
    have hp : ∏ i, A.z β i ^ a β i ∈ A.ring β := prod_mem fun i _ => pow_mem (aux_mem_lem_1718 A β i) _
    have hp0 : ∏ i, A.z β i ^ a β i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (aux_ne_zero_lem_125 A β i)
    have hq : P.w 3 (l β 3) / P.w 2 (l β 2) ∈ A.ring β := by
      have h := mul_mem F.2.2.1 hp
      rwa [div_mul_cancel₀ _ hp0] at h
    have hj : P.w 3 j / P.w 2 (l β 2) ∈ O := by
      apply hβ
      have h := mul_mem ((F.1 3).2 j) hq
      have he : P.w 3 j / P.w 3 (l β 3) * (P.w 3 (l β 3) / P.w 2 (l β 2)) = P.w 3 j / P.w 2 (l β 2) := by
        field_simp
      rwa [he] at h
    refine ⟨l β 2, ?_⟩
    calc O.valuation (P.w 3 j) = O.valuation (P.w 3 j / P.w 2 (l β 2)) * O.valuation (P.w 2 (l β 2)) := by
          rw [← map_mul, div_mul_cancel₀ _ hx2]
      _ ≤ 1 * O.valuation (P.w 2 (l β 2)) := mul_le_mul_left ((O.valuation_le_one_iff _).2 hj) _
      _ = O.valuation (P.w 2 (l β 2)) := one_mul _
  have h_step_54337 : U.Le 0 P.θ := by
    choose B hB using fun j => h_step_38824.aux_sym_5639 (Fin P.len) (P.w 2) (P.w 3 j) (hw 2) (hw 3 j) (hdom j)
    refine ⟨|Real.log (∑ j, B j)|, fun φ _ => ?_⟩
    have h2 := aux_lt_lem_411 φ (aux_sym_8036 2)
    have h3 := aux_lt_lem_411 φ (aux_sym_8036 3)
    have hle : aux_sym_1914 (φ.aux_sym_317 (P.w 3)) ≤ (∑ j, B j) * aux_sym_1914 (φ.aux_sym_317 (P.w 2)) :=
      calc aux_sym_1914 (φ.aux_sym_317 (P.w 3)) = ∑ j, ‖φ.val (P.w 3 j)‖ ^ 2 := rfl
        _ ≤ ∑ j, B j * aux_sym_1914 (φ.aux_sym_317 (P.w 2)) := Finset.sum_le_sum fun j _ => hB j φ
        _ = (∑ j, B j) * aux_sym_1914 (φ.aux_sym_317 (P.w 2)) := (Finset.sum_mul _ _ _).symm
    have hS : 0 < ∑ j, B j := by
      by_contra hS
      nlinarith [not_lt.1 hS]
    have aux_sym_5417 : Real.log (aux_sym_1914 (φ.aux_sym_317 (P.w 3))) ≤ Real.log (∑ j, B j) + Real.log (aux_sym_1914 (φ.aux_sym_317 (P.w 2))) := by
      rw [← Real.log_mul hS.ne' h2.ne']
      exact Real.log_le_log h3 hle
    simp only [Pi.zero_apply, AuxNs28.θ, Pi.sub_apply, AuxNs28.aux_decl_202]
    linarith [le_abs_self (Real.log (∑ j, B j))]
  have h_step_23399 : ∀ γ, (T γ).aux_sym_72 P.aux_sym_7269 := fun γ => by
    rw [h_step_35859]
    have hx := (h_step_34073 (b γ)).1 4
    have hd := (h_step_54001 (b γ) (T γ) (hdisc γ) (h_step_23016 γ)).2 (P.len + 1) (Fin.cons 1 (P.w 4))
    rcases (h_step_34073 (b γ)).2.1 with h | h
    · refine ⟨_, hdiff γ 1 (one_mem R), hd 1 one_ne_zero (one_mem R) (by simp) ?_ ⟨0, by simp, by simp⟩⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp only [Fin.cons_succ, div_one]
        have h' := mul_mem (hx.2 j) h
        rwa [div_mul_cancel₀ _ hx.1] at h'
    · refine ⟨_, hdiff γ _ (hw 4 (l (b γ) 4)), hd _ hx.1 (hw _ _) (hwi _ _) ?_
        ⟨(l (b γ) 4).succ, by simp [div_self hx.1], by simpa using hx.1⟩⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa [one_div] using h
      · simpa using hx.2 j
  refine ⟨h_step_31574, h_step_36237, N, b, T, A.aux_sym_257 U c, (P.m : ℝ)⁻¹ • aux_decl_386 A U c ω, fun γ => aux_sym_7939.val (A.σ (b γ)),
    A.a ∘ b, h_step_36678, hat, aux_lem_6993 h_step_22516 (by positivity), aux_lem_6993 h_step_22545 (by positivity), h_step_54337, by rw [h_step_31453]; exact h_step_52155,
    h_step_45624, fun γ => ⟨hθ γ, hκ γ, ⟨_, hdiff γ _ (h_step_17833.1 _), hat.aux_sym_4197 γ⟩, ?_,
      ⟨_, hdiff γ _ (h_step_45549 _).1, h_step_26261 (b γ) (T γ) (hdisc γ) (h_step_23016 γ)⟩, h_step_23399 γ,
      fun i => ⟨_, hdiff γ _ (hw _ _), aux_sym_9871 γ i⟩⟩⟩
  rw [h_step_31453]
  exact ⟨_, hdiff γ _ (h_step_28782 _).1, h_step_42210 (b γ) (T γ) (hdisc γ) (h_step_23016 γ)⟩

end aux_sym_5167.aux_sym_7962.Cone
