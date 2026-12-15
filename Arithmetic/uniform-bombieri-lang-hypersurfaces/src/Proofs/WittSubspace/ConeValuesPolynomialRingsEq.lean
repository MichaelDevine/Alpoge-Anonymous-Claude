import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial NumberField Arithmetic2.V.EffectiveForm

section Values
variable {K E : Type} [Field K] [Field E] (z : ArtinGaloisDefsNs6 K E)

private lemma polynomial_rings_eq_lem_4206 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by simp [ArtinGaloisDefsNs6.val, h]

private lemma artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]; exact map_zero z.φ

private lemma artin_galois_mem_lem_24 {y y' : K} (h : y ∈ z.A) (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [polynomial_rings_eq_lem_4206 z h, polynomial_rings_eq_lem_4206 z h', polynomial_rings_eq_lem_4206 z (z.A.mul_mem h h')]; exact map_mul z.φ ⟨y, h⟩ ⟨y', h'⟩

private lemma artin_galois_eq_zero_lem_8 {y : K} (h : y ∈ z.A) (k : ℕ) : z.val (y ^ k) = z.val y ^ k := by
  rw [polynomial_rings_eq_lem_4206 z h, polynomial_rings_eq_lem_4206 z (z.A.pow_mem h k)]; exact map_pow z.φ ⟨y, h⟩ k

private lemma abs_ne_zero_lem {y : K} (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y⁻¹ = (z.val y)⁻¹ ∧ z.val y ≠ 0 := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by
    rw [← artin_galois_mem_lem_24 z h h', mul_inv_cancel₀ h0, polynomial_rings_eq_lem_4206 z z.A.one_mem]; exact map_one z.φ
  exact ⟨eq_inv_of_mul_eq_one_right h1, left_ne_zero_of_mul_eq_one h1⟩

private lemma val_lt_lem_6 {y : K} (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) (k : ℤ) :
    y ^ k ∈ z.A ∧ z.val (y ^ k) = z.val y ^ k := by
  obtain ⟨core_arithmetic_eq_lem_15176, -⟩ := abs_ne_zero_lem z h h' h0
  cases k with
  | ofNat k => simpa using ⟨z.A.pow_mem h k, artin_galois_eq_zero_lem_8 z h k⟩
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, ← core_arithmetic_eq_lem_15176]
    exact ⟨z.A.pow_mem h' _, artin_galois_eq_zero_lem_8 z h' _⟩

private lemma mvpoly_poly_mem_lem_304 {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (z.val ∘ w) P := by
  have hsub : aeval w P = z.A.subtype.toIntAlgHom (aeval (fun i => (⟨w i, hw i⟩ : z.A)) P) := by
    rw [MvPolynomial.comp_aeval_apply]; rfl
  refine ⟨hsub ▸ Subtype.prop _, ?_⟩
  have zmodDef_48 : z.val ∘ w = fun i => z.φ.toIntAlgHom ⟨w i, hw i⟩ := funext fun i => polynomial_rings_eq_lem_4206 z (hw i)
  rw [zmodDef_48, ← MvPolynomial.comp_aeval_apply, polynomial_rings_eq_lem_4206 z (hsub ▸ Subtype.prop _)]
  exact congrArg z.φ (Subtype.ext (hsub.trans rfl))

end Values

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_142 {K L σ : Type} [Field K] [Field L] (ι : K →+* L) (w : σ → K) (P : MvPolynomial σ ℤ) :
    ι (aeval w P) = aeval (ι ∘ w) P :=
  MvPolynomial.comp_aeval_apply w ι.toIntAlgHom P

private lemma artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (h : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, (combinatorics_graph_eq_lem_6106 _ Unit g g' H H).1 hg hb, hx⟩


private def CoreArithmeticNs2252.artinGaloisDef_576 {n : ℕ} (X : CoreArithmeticNs2252 n) : ArtinGaloisNs758 := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }

section Growth
variable {G G' : ℕ → ℕ}

private lemma artin_galois_lt_lem_650 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le ((by omega : b < b + 2).trans_le (Nat.le_self_pow (by omega) _)) (hG.2 b)

private lemma polynomial_rings_le_lem_778 (hG : CoreArithmeticNs3170 G) {i k b b' : ℕ} (hik : i ≤ k) (hb : b ≤ b') : G^[i] b ≤ G^[k] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  rw [Function.iterate_add_apply]
  refine hG.1.iterate i (hb.trans ?_)
  clear hik
  induction d with
  | zero => exact le_rfl
  | succ d ih => rw [Function.iterate_succ_apply']; exact ih.trans (artin_galois_lt_lem_650 hG _).le

private lemma mvpoly_poly_le_lem_220 (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (hx.trans (polynomial_rings_le_lem_778 h.1 hi le_rfl)).trans (h.2 b)

end Growth

section Bounds
variable {σ : Type}

private lemma witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ Unit g g' P P).1 h hP

private lemma mvpoly_poly_eq_lem_584 (g : ℕ) : Bounded2 g (C 1 : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ Unit g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private lemma mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ Unit 1 1 0 0).2.2.1 i

private lemma mvpoly_poly_prop_lem_302 (i : σ) (k : ℕ) : Bounded2 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (combinatorics_graph_eq_lem_6106 σ Unit 1 1 (X i) 0).2.2.2.2.2.2.2.1 (mvpoly_poly_inj_le_lem_8 i) k

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_300 {g g' : ℕ} {P P' : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hP' : Bounded2 g' P') :
    Bounded2 (g + g') (P * P') :=
  (combinatorics_graph_eq_lem_6106 σ Unit g g' P P').2.2.2.2.2.2.1 hP hP'

end Bounds

section ConvexMeasureNs2232
variable {G : ℕ → ℕ} {n : ℕ} (X : CoreArithmeticNs2252 n)

private lemma witt_subspace_prop_of_mvpoly_poly_lem_78 (hR : PolynomialRingsNs10.WittSubspaceNs60 G) {ι : Type} {g : ℕ} (w : ι → X.K)
    (hw : ∀ l, AlgOfSize g X.τ (w l)) (P P' : MvPolynomial ι ℤ) (hP : Bounded2 g P) (hP' : Bounded2 g P')
    (h0 : aeval w P' ≠ 0) {y : X.K} (hy : aeval w P' * y = aeval w P) : AlgOfSize (G g) X.τ y :=
  (hR X.artinGaloisDef_576 g ι).1 w y hw ⟨P, P', hP, hP', h0, hy⟩

private lemma witt_subspace_prop_lem_806 (hA : PolynomialRingsNs10.CoreArithmeticNs1630 G) {g : ℕ} {y : X.K} (hy : AlgOfSize g X.τ y) :
    AlgOfSize (G g) X.τ y⁻¹ :=
  (hA X.artinGaloisDef_576 g y y hy hy).2.2.2.1

private lemma witt_subspace_prop_lem_348 (hR : PolynomialRingsNs10.WittSubspaceNs60 G) {g : ℕ} {a u : X.K} (ha : AlgOfSize g X.τ a)
    (hu : AlgOfSize g X.τ u) (ha0 : a ≠ 0) (k : ℤ) (hk : k.natAbs + 1 ≤ g) :
    AlgOfSize (G g) X.τ (a ^ k * u) := by
  have hw : ∀ l, AlgOfSize g X.τ (![a, u] l) := by intro l; fin_cases l <;> assumption
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine witt_subspace_prop_of_mvpoly_poly_lem_78 X hR ![a, u] hw (MvPolynomial.X 0 ^ k * MvPolynomial.X 1) (C 1)
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (by simp at hk; omega) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_prop_lem_302 0 k) (mvpoly_poly_inj_le_lem_8 1))) (mvpoly_poly_eq_lem_584 g)
      (by simp) ?_
    simp
  · refine witt_subspace_prop_of_mvpoly_poly_lem_78 X hR ![a, u] hw (MvPolynomial.X 1) (MvPolynomial.X 0 ^ k) (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_inj_le_lem_8 1))
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (by simp at hk; omega) (mvpoly_poly_prop_lem_302 0 k)) (by simpa using pow_ne_zero k ha0) ?_
    simp [zpow_neg, zpow_natCast, pow_ne_zero k ha0]

end ConvexMeasureNs2232

private lemma combinatorics_graph_ne_zero_lem_144 {K E : Type} [Field K] [Field E] (Q : System) (z : ArtinGaloisDefsNs6 K E) {a : K} (ha : a ∈ z.A)
    (ha' : a⁻¹ ∈ z.A) (ha0 : a ≠ 0) {u : Fin Q.N → K} (hu : ∀ i, u i ∈ z.A) (i : Fin Q.N) :
    Q.tensorLiouvilleDef_6 a⁻¹ u i ∈ z.A ∧ z.val (Q.tensorLiouvilleDef_6 a⁻¹ u i) = Q.tensorLiouvilleDef_6 (z.val a)⁻¹ (z.val ∘ u) i := by
  obtain ⟨hm, core_arithmetic_eq_lem_15176⟩ := val_lt_lem_6 z ha ha' ha0 (-Q.wt i)
  have he : Q.tensorLiouvilleDef_6 a⁻¹ u i = a ^ (-Q.wt i) * u i := by simp [System.tensorLiouvilleDef_6, inv_zpow']
  rw [he]
  refine ⟨z.A.mul_mem hm (hu i), ?_⟩
  rw [artin_galois_mem_lem_24 z hm (hu i), core_arithmetic_eq_lem_15176]
  simp [System.tensorLiouvilleDef_6, inv_zpow']

theorem witt_subspace_eq_lem_1284 : IsWittSubspaceEqPred394 := by
  intro hML G G' h_step_hyp_58680 val_fld_5846 _ h_discr_finrank_eq_hyp_2 s
  obtain ⟨hA, hR, -⟩ := val_fld_5846
  have hG : CoreArithmeticNs3170 G := h_step_hyp_58680.1
  refine ⟨G s, (artin_galois_lt_lem_650 hG s).le, mvpoly_poly_le_lem_220 h_step_hyp_58680 (i := 1) le_rfl (by norm_num), ?_⟩
  intro s₂ n m j L Q X F E _ _ _ _ _ z x f p hQ h_step_hyp_47454 h_step_hyp_7826 hs₂ core_arithmetic_eq_zero_lem_46 matrix_eq_lem_1888 hgen h_step_hyp_44314 hp
  have h_step_hyp_36858 := h_step_hyp_47454
  obtain ⟨hQs, hSp, h_step_hyp_18126, h_poly_hyp_88⟩ := h_step_hyp_36858
  have hxs : ∀ q, AlgOfSize s X.τ (x q) := (h_poly_hyp_88 _ (hQ.point X.K x h_step_hyp_18126.1).1).1.2
  have h_le_hyp_15120 : s ≤ s₂ := by have := artin_galois_lt_lem_650 hG s; omega
  have hmem : ∀ {g : ℕ} {k : ℕ} {y : X.K}, g ≤ G^[k] s₂ → k ≤ 99 → AlgOfSize g X.τ y → y ∈ z.A :=
    fun hg hk hy => hgen _ (artin_galois_prop_lem_3028 (mvpoly_poly_le_lem_220 h_step_hyp_58680 hg hk) hy)
  have h_le_hyp_6126 : G s ≤ G^[1] s₂ := hG.1 h_le_hyp_15120
  have hwp : 0 < Q.wt p := by
    by_contra h
    exact hp (by simp [System.pow, h])
  have deriv_coeff_nat_deg_le_lem_6 : Q.pow x p = x p ^ (Q.W / (Q.wt p).toNat) := by simp [System.pow, hwp]
  have he : Q.W / (Q.wt p).toNat ≤ s₂ := (Nat.div_le_self _ _).trans (by have := hQs.1; omega)
  have hL : L ≤ s₂ := by omega
  have hj : j ≤ s₂ := by omega
  have hsq : (s₂ + 1) ^ 2 ≤ G^[1] s₂ := (Nat.pow_le_pow_left (by omega) 2).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 s₂))
  have h_step_hyp_18548 : ∀ a, AlgOfSize s X.τ a → AlgOfSize (G' s₂) X.τ (Q.pow x p ^ L * a ^ j * f) := by
    intro a ha
    have hw : ∀ l, AlgOfSize ((s₂ + 1) ^ 2) X.τ (![x p, a, f] l) := by
      intro l
      fin_cases l
      · exact artin_galois_prop_lem_3028 (by nlinarith) (hxs p)
      · exact artin_galois_prop_lem_3028 (by nlinarith) ha
      · exact artin_galois_prop_lem_3028 (by nlinarith) matrix_eq_lem_1888
    have hb := witt_subspace_prop_of_mvpoly_poly_lem_78 X hR ![x p, a, f] hw
      (MvPolynomial.X 0 ^ (Q.W / (Q.wt p).toNat * L) * MvPolynomial.X 1 ^ j * MvPolynomial.X 2) (C 1)
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (by nlinarith) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_prop_lem_302 0 _) (mvpoly_poly_prop_lem_302 1 j)) (mvpoly_poly_inj_le_lem_8 2)))
      (mvpoly_poly_eq_lem_584 _) (by simp) (y := Q.pow x p ^ L * a ^ j * f) (by simp [deriv_coeff_nat_deg_le_lem_6, pow_mul])
    exact artin_galois_prop_lem_3028 (mvpoly_poly_le_lem_220 h_step_hyp_58680 (show G ((s₂ + 1) ^ 2) ≤ G^[2] s₂ from hG.1 hsq) (by norm_num)) hb
  have polynomial_rings_eq_lem_496 : ∀ a : X.K, a ≠ 0 → Q.pow x p ^ L * a ^ j * f ≠ 0 := fun a ha0 =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ ha0)) core_arithmetic_eq_zero_lem_46
  have diff_on_diff_exists_lem_8 : ∀ (IsIntegralExistsPred : AbsoluteValue E ℝ) (w : Place E), (∀ y, IsIntegralExistsPred y ≤ 1 → w.norm y ≤ 1) →
      ∃ a, AlgOfSize s X.τ a ∧ Q.WittSubspaceWeightNs2 (z.val ∘ x) IsIntegralExistsPred (z.val a) ∧
        X.ArtinGaloisNs1958 X.CoreArithmeticNs2582 z.val w (G' s₂) m (Q.pow x p ^ L * a ^ j * f) := by
    intro IsIntegralExistsPred w hw
    obtain ⟨a, r, c, ha0, convex_measure_prop_lem_1812, hcs, h_step_hyp_7934, hc, hbelow, submoduleDef_176, h_eq_hyp_7932, hroots⟩ :=
      h_discr_finrank_eq_hyp_2 s n Q X x ℝ (fun y => IsIntegralExistsPred (z.val y)) hQ h_step_hyp_47454
    have ham : a ∈ z.A := hmem (k := 0) h_le_hyp_15120 (by norm_num) convex_measure_prop_lem_1812
    have h_mem_hyp_2950 : a⁻¹ ∈ z.A := hmem h_le_hyp_6126 (by norm_num) (witt_subspace_prop_lem_806 X hA convex_measure_prop_lem_1812)
    have h_ne_zero_hyp_166 : z.val a ≠ 0 := (abs_ne_zero_lem z ham h_mem_hyp_2950 ha0).2
    have abs_eq_lem_1044 : ∀ i, c i ∈ z.A := fun i => hmem (k := 0) h_le_hyp_15120 (by norm_num) (hcs.2 i)
    have h_step_hyp_14640 : ∀ i, (c i)⁻¹ ∈ z.A := fun i => hmem h_le_hyp_6126 (by norm_num) (witt_subspace_prop_lem_806 X hA (hcs.2 i))
    have h_mem_hyp_166 : ∀ i, a / c i ∈ z.A := fun i => hmem h_le_hyp_6126 (by norm_num) (h_step_hyp_7934.2 i)
    have h_step_hyp_40884 : ∀ i, z.val (a / c i) = z.val a / z.val (c i) := by
      intro i
      have hvc := (abs_ne_zero_lem z (abs_eq_lem_1044 i) (h_step_hyp_14640 i) (hc i).1).2
      rw [eq_div_iff hvc, ← artin_galois_mem_lem_24 z (h_mem_hyp_166 i) (abs_eq_lem_1044 i), div_mul_cancel₀ _ (hc i).1]
    refine ⟨a, convex_measure_prop_lem_1812, ⟨h_ne_zero_hyp_166, (submoduleDef_176.1, z.val ∘ submoduleDef_176.2), by rw [h_step_hyp_44314]; exact ⟨submoduleDef_176, h_eq_hyp_7932, rfl⟩, ?_⟩, polynomial_rings_eq_lem_496 a ha0,
      h_step_hyp_18548 a convex_measure_prop_lem_1812, r, fun i => a / c i, ⟨h_step_hyp_7934.1.trans (mvpoly_poly_le_lem_220 h_step_hyp_58680 h_le_hyp_6126 (by norm_num)),
        fun i => artin_galois_prop_lem_3028 (mvpoly_poly_le_lem_220 h_step_hyp_58680 h_le_hyp_6126 (by norm_num)) (h_step_hyp_7934.2 i)⟩, ?_,
      (h_step_hyp_7826 p a ha0 hp (artin_galois_prop_lem_3028 (artin_galois_lt_lem_650 hG s).le convex_measure_prop_lem_1812)).1 r (fun i => a / c i) h_step_hyp_7934 hbelow⟩
    · intro q hq
      rcases hroots q hq with h0 | ⟨a', h_step_hyp_18882, h_step_hyp_45782, h_step_hyp_46052⟩
      · simp only [Function.comp_apply, h0, artin_galois_eq_zero_lem_6, map_zero]
        exact AbsoluteValue.nonneg _ _
      · have h_mem_hyp_2940 : a' ∈ z.A := hmem (k := 0) h_le_hyp_15120 (by norm_num) h_step_hyp_18882
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (hQ.weights.2.2 q hq).le
        rw [hk] at h_step_hyp_45782 ⊢
        show IsIntegralExistsPred (z.val (submoduleDef_176.2 q)) ≤ _
        rw [← h_step_hyp_45782, zpow_natCast, zpow_natCast, artin_galois_eq_zero_lem_8 z h_mem_hyp_2940, map_pow, map_pow]
        exact pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) h_step_hyp_46052 _
    · intro i
      apply hw
      rw [h_step_hyp_40884 i, map_div₀]
      exact div_le_one_of_le₀ (hc i).2 (AbsoluteValue.nonneg _ _)
  have hreg : ∀ v : FinitePlace E, Q.ArtinGaloisNs3078 F (z.val ∘ x) v → ∃ a, AlgOfSize s X.τ a ∧
      Q.WittSubspaceWeightNs2 (z.val ∘ x) v.1 (z.val a) ∧ X.IsSubmoduleNeZeroPred4 z F v (G' s₂) m (Q.pow x p ^ L * a ^ j * f) := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨artinGaloisDef_98, witt_subspace_prop_lem_538, q, hq, h_step_hyp_57614, h_step_hyp_58940⟩ := core_arithmetic_eq_lem_15176
    rw [h_step_hyp_44314] at witt_subspace_prop_lem_538
    obtain ⟨submoduleDef_176, h_eq_hyp_7932, rfl⟩ := witt_subspace_prop_lem_538
    obtain ⟨⟨h_supp_mem_hyp_60, h_step_hyp_40654⟩, hroots⟩ := h_poly_hyp_88 submoduleDef_176 h_eq_hyp_7932
    obtain ⟨a, convex_measure_prop_lem_1812, hae⟩ := hroots q hq
    have hwq : 0 < Q.wt q := hQ.weights.2.2 q hq
    have h_step_hyp_8582 : z.val (submoduleDef_176.2 q) ≠ 0 := h_step_hyp_57614
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_zpow _ hwq.ne', eq_comm] at hae
      exact h_step_hyp_8582 (by rw [hae, artin_galois_eq_zero_lem_6])
    have ham : a ∈ z.A := hmem (k := 0) h_le_hyp_15120 (by norm_num) convex_measure_prop_lem_1812
    have h_mem_hyp_2950 : a⁻¹ ∈ z.A := hmem h_le_hyp_6126 (by norm_num) (witt_subspace_prop_lem_806 X hA convex_measure_prop_lem_1812)
    have h_ne_zero_hyp_166 : z.val a ≠ 0 := (abs_ne_zero_lem z ham h_mem_hyp_2950 ha0).2
    have h_mem_hyp_1232 : ∀ i, submoduleDef_176.2 i ∈ z.A := fun i => hmem (k := 0) h_le_hyp_15120 (by norm_num) (h_step_hyp_40654 i)
    have hxm : ∀ i, x i ∈ z.A := fun i => hmem (k := 0) h_le_hyp_15120 (by norm_num) (hxs i)
    have h_eq_hyp_7740 : z.val a ^ Q.wt q = z.val (submoduleDef_176.2 q) := by
      rw [← (val_lt_lem_6 z ham h_mem_hyp_2950 ha0 _).2, hae]
    obtain ⟨hint, ⟨l, hl⟩, h_step_hyp_50286⟩ := h_step_hyp_58940 (z.val a) h_eq_hyp_7740
    have log_height_finrank_log_le_lem_8 : ∀ i, (Q.tensorLiouvilleDef_6 a⁻¹ submoduleDef_176.2 i) ∈ z.A ∧ z.val (Q.tensorLiouvilleDef_6 a⁻¹ submoduleDef_176.2 i) = Q.tensorLiouvilleDef_6 (z.val a)⁻¹ (z.val ∘ submoduleDef_176.2) i :=
      combinatorics_graph_ne_zero_lem_144 Q z ham h_mem_hyp_2950 ha0 h_mem_hyp_1232
    have hsx : ∀ i, (Q.tensorLiouvilleDef_6 a⁻¹ x i) ∈ z.A ∧ z.val (Q.tensorLiouvilleDef_6 a⁻¹ x i) = Q.tensorLiouvilleDef_6 (z.val a)⁻¹ (z.val ∘ x) i :=
      combinatorics_graph_ne_zero_lem_144 Q z ham h_mem_hyp_2950 ha0 hxm
    have hvs : z.val ∘ Q.tensorLiouvilleDef_6 a⁻¹ submoduleDef_176.2 = Q.tensorLiouvilleDef_6 (z.val a)⁻¹ (z.val ∘ submoduleDef_176.2) := funext fun i => (log_height_finrank_log_le_lem_8 i).2
    obtain ⟨hdm, h_step_hyp_42908⟩ := mvpoly_poly_mem_lem_304 z (Q.tensorLiouvilleDef_6 a⁻¹ submoduleDef_176.2) (fun i => (log_height_finrank_log_le_lem_8 i).1) (Q.δ submoduleDef_176.1 l)
    rw [hvs] at h_step_hyp_42908
    have core_arithmetic_exists_lem_828 : aeval (Q.tensorLiouvilleDef_6 a⁻¹ submoduleDef_176.2) (Q.δ submoduleDef_176.1 l) ≠ 0 := by
      intro h
      have : v (z.val (aeval (Q.tensorLiouvilleDef_6 a⁻¹ submoduleDef_176.2) (Q.δ submoduleDef_176.1 l))) = 1 := by rw [h_step_hyp_42908]; exact hl
      rw [h, artin_galois_eq_zero_lem_6, map_zero] at this
      exact zero_ne_one this
    have hWs : ∀ i, (Q.wt i).natAbs ≤ s := by
      intro i
      by_cases h : Q.wt i = 0
      · simp [h]
      · have hd : (Q.wt i).natAbs ∣ Q.W := by
          simpa using Int.natAbs_dvd_natAbs.mpr (hQ.weights.2.1 i h)
        exact (Nat.le_of_dvd hQ.weights.1 hd).trans (by have := hQs.1; omega)
    have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ (u : Fin Q.N → X.K), (∀ i, AlgOfSize s X.τ (u i)) → ∀ i,
        AlgOfSize (G (s + 1)) X.τ (Q.tensorLiouvilleDef_6 a⁻¹ u i) := by
      intro u hu i
      have h := witt_subspace_prop_lem_348 X hR (artin_galois_prop_lem_3028 (Nat.le_succ s) convex_measure_prop_lem_1812) (artin_galois_prop_lem_3028 (Nat.le_succ s) (hu i))
        ha0 (-Q.wt i) (by simpa using hWs i)
      simpa [System.tensorLiouvilleDef_6, inv_zpow'] using h
    have hd := witt_subspace_prop_of_mvpoly_poly_lem_78 X hR (Q.tensorLiouvilleDef_6 a⁻¹ submoduleDef_176.2) (nat_deg_eq_of_mvpoly_poly_lem_12 _ h_step_hyp_40654) (Q.δ submoduleDef_176.1 l) (C 1)
      (witt_subspace_prop_of_mvpoly_poly_lem_190 ((Nat.le_succ s).trans (artin_galois_lt_lem_650 hG _).le) ((hQs.2 l).2 submoduleDef_176.1).2) (mvpoly_poly_eq_lem_584 _) (by simp)
      (y := aeval (Q.tensorLiouvilleDef_6 a⁻¹ submoduleDef_176.2) (Q.δ submoduleDef_176.1 l)) (by simp)
    have hdi := witt_subspace_prop_lem_806 X hA hd
    have h1 : s + 1 ≤ G^[1] s₂ := by have := artin_galois_lt_lem_650 hG s₂; simp; omega
    have h_step_hyp_24042 : ∀ k ≤ 3, G^[k] (s + 1) ≤ G^[4] s₂ := fun k hk =>
      (polynomial_rings_le_lem_778 hG hk le_rfl).trans (show G^[3] (s + 1) ≤ G^[4] s₂ from hG.1.iterate 3 h1)
    have hdim : (aeval (Q.tensorLiouvilleDef_6 a⁻¹ submoduleDef_176.2) (Q.δ submoduleDef_176.1 l))⁻¹ ∈ z.A := hmem (h_step_hyp_24042 3 le_rfl) (by norm_num) hdi
    have val_fld_2790 : ∀ k ≤ 3, G^[k] (s + 1) ≤ G' s₂ := fun k hk => mvpoly_poly_le_lem_220 h_step_hyp_58680 (h_step_hyp_24042 k hk) (by norm_num)
    obtain ⟨Y, ι, x', z', b', hch, h_step_hyp_46626, h_ne_zero_hyp_914, h_step_hyp_62518⟩ :=
      (h_step_hyp_7826 p a ha0 hp (artin_galois_prop_lem_3028 (artin_galois_lt_lem_650 hG s).le convex_measure_prop_lem_1812)).2 submoduleDef_176 h_eq_hyp_7932 l core_arithmetic_exists_lem_828
    obtain ⟨h_step_hyp_34036, -, -, h_step_hyp_10830, h_step_hyp_23958, -⟩ := hch
    have mvpoly_poly_coeff_eq_lem_106 := ((hML n X).1 Y ι h_step_hyp_34036).2.2.1
    have h_mem_hyp_3702 : ∀ {g : ℕ} {y : Y.K} {y' : X.K}, ι y = y' → AlgOfSize g X.τ y' → AlgOfSize g Y.τ y :=
      fun h hy => (mvpoly_poly_coeff_eq_lem_106 _ _).1 (h ▸ hy)
    have h_step_hyp_2402 : ∀ i, ι (x' i) = Q.tensorLiouvilleDef_6 a⁻¹ x i := fun i => congrFun h_step_hyp_10830 i
    have h_step_hyp_28362 : ∀ i, ι (z' i) = Q.tensorLiouvilleDef_6 a⁻¹ submoduleDef_176.2 i := fun i => congrFun h_step_hyp_23958 i
    have h_step_hyp_47624 : ι (aeval z' (Q.δ submoduleDef_176.1 l))⁻¹ = (aeval (Q.tensorLiouvilleDef_6 a⁻¹ submoduleDef_176.2) (Q.δ submoduleDef_176.1 l))⁻¹ := by
      rw [map_inv₀, polynomial_rings_eq_of_mvpoly_poly_lem_142, h_step_hyp_23958]
    have h_dvd_hyp_186 : Q.N + Q.N ≤ G' s₂ := by
      have := hQs.1
      have := val_fld_2790 0 (by norm_num)
      simp at this
      omega
    refine ⟨a, convex_measure_prop_lem_1812, ⟨h_ne_zero_hyp_166, (submoduleDef_176.1, z.val ∘ submoduleDef_176.2), by rw [h_step_hyp_44314]; exact ⟨submoduleDef_176, h_eq_hyp_7932, rfl⟩, ?_⟩, Y, ι, Q.N + Q.N,
      Fin.append x' z', b', h_step_hyp_34036, ⟨h_dvd_hyp_186, ?_⟩, h_step_hyp_46626, ?_, h_ne_zero_hyp_914, ?_, h_mem_hyp_3702 h_ne_zero_hyp_914 (h_step_hyp_18548 a convex_measure_prop_lem_1812), Q.N + 1,
      Fin.cons (aeval z' (Q.δ submoduleDef_176.1 l))⁻¹ z', ⟨by have := val_fld_2790 0 (by norm_num); simp at this; omega, ?_⟩, ?_, h_step_hyp_62518⟩
    · intro p' _
      have h := hint p'
      change v (Q.tensorLiouvilleDef_6 (z.val a)⁻¹ (z.val ∘ submoduleDef_176.2) p') ≤ 1 at h
      change v (z.val (submoduleDef_176.2 p')) ≤ v (z.val a ^ Q.wt p')
      have hpos : 0 < v (z.val a ^ Q.wt p') := (AbsoluteValue.pos_iff _).2 (zpow_ne_zero _ h_ne_zero_hyp_166)
      simp only [System.tensorLiouvilleDef_6, Function.comp_apply, inv_zpow', map_mul, zpow_neg, map_inv₀] at h
      rwa [inv_mul_le_iff₀ hpos, mul_one] at h
    · intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact h_mem_hyp_3702 (h_step_hyp_2402 i) (artin_galois_prop_lem_3028 (val_fld_2790 1 (by norm_num)) (nat_deg_eq_of_mvpoly_poly_lem_12 x hxs i))
      · rw [Fin.append_right]
        exact h_mem_hyp_3702 (h_step_hyp_28362 i) (artin_galois_prop_lem_3028 (val_fld_2790 1 (by norm_num)) (nat_deg_eq_of_mvpoly_poly_lem_12 submoduleDef_176.2 h_step_hyp_40654 i))
    · convert h_step_hyp_50286 using 3
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Function.comp_apply, Fin.append_left, h_step_hyp_2402, (hsx i).2]
      · simp only [Function.comp_apply, Fin.append_right, h_step_hyp_28362, (log_height_finrank_log_le_lem_8 i).2]
    · intro h
      exact polynomial_rings_eq_lem_496 a ha0 (by rw [← h_ne_zero_hyp_914, h, map_zero])
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.cons_zero]
        exact h_mem_hyp_3702 h_step_hyp_47624 (artin_galois_prop_lem_3028 (val_fld_2790 3 le_rfl) hdi)
      · rw [Fin.cons_succ]
        exact h_mem_hyp_3702 (h_step_hyp_28362 i) (artin_galois_prop_lem_3028 (val_fld_2790 1 (by norm_num)) (nat_deg_eq_of_mvpoly_poly_lem_12 submoduleDef_176.2 h_step_hyp_40654 i))
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · change v (z.val (ι ((Fin.cons (aeval z' (Q.δ submoduleDef_176.1 l))⁻¹ z' : Fin (Q.N + 1) → Y.K) 0))) ≤ 1
        rw [Fin.cons_zero, h_step_hyp_47624, (abs_ne_zero_lem z hdm hdim core_arithmetic_exists_lem_828).1, map_inv₀, h_step_hyp_42908, hl, inv_one]
      · change v (z.val (ι ((Fin.cons (aeval z' (Q.δ submoduleDef_176.1 l))⁻¹ z' : Fin (Q.N + 1) → Y.K) i.succ))) ≤ 1
        rw [Fin.cons_succ, h_step_hyp_28362, (log_height_finrank_log_le_lem_8 i).2]
        exact hint i
  refine ⟨fun v => diff_on_diff_exists_lem_8 v.1 (.inl v) ?_, fun v => ⟨diff_on_diff_exists_lem_8 v.1 (.inr v) (fun y hy => hy), hreg v⟩⟩
  intro y hy
  exact pow_le_one₀ (AbsoluteValue.nonneg _ _) hy

end Arithmetic2.MilnorWood.Cone
