import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs9

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938

namespace AuxNs4095

theorem aux_iff_lem_597 {K L : Type} [Field K] [Field L] (φ : K →+* L) (O : ValuationSubring L)
    (x y : K) : (O.comap φ).valuation x ≤ (O.comap φ).valuation y ↔
      O.valuation (φ x) ≤ O.valuation (φ y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨φ a, ValuationSubring.mem_comap.1 a.2⟩, by simp [← ha]⟩
  · rintro ⟨b, hb⟩
    by_cases hy : y = 0
    · subst hy
      have h0 : φ x = 0 := by rw [← hb]; simp
      have hx : x = 0 := (map_eq_zero φ).1 h0
      exact ⟨0, by simp [hx]⟩
    · have h_step_9063 : φ y ≠ 0 := (map_ne_zero φ).2 hy
      have hxy : φ (x / y) = b := by rw [map_div₀, ← hb, mul_div_cancel_right₀ _ h_step_9063]
      refine ⟨⟨x / y, ValuationSubring.mem_comap.2 (hxy ▸ b.2)⟩, ?_⟩
      exact div_mul_cancel₀ x hy

theorem aux_lem_319 {K : Type} [Field K] (O : ValuationSubring K) {x : K} (h1 : x ∈ O)
    (h2 : x⁻¹ ∈ O) (hx : x ≠ 0) : O.valuation x = 1 := by
  have hu : IsUnit (⟨x, h1⟩ : O) :=
    IsUnit.of_mul_eq_one (⟨x⁻¹, h2⟩ : O) (Subtype.ext (by simp [hx]))
  simpa using (ValuationSubring.valuation_eq_one_iff O ⟨x, h1⟩).1 hu

theorem aeval_eq_of_mvpoly_lem_4 {L L' : Type} [CommRing L] [CommRing L'] (φ : L →+* L') {N : ℕ}
    (y : Fin N → L) (p : MvPolynomial (Fin N) ℤ) : aeval (φ ∘ y) p = φ (aeval y p) := by
  have h := MvPolynomial.comp_aeval_apply y φ.toIntAlgHom p
  simpa [Function.comp_def] using h.symm

theorem aux_sym_8037 {K : Type} [Field K] (O : ValuationSubring K) {N : ℕ}
    (p : MvPolynomial (Fin N) ℤ) {y : Fin N → K} (hy : ∀ i, y i ∈ O) : aeval y p ∈ O := by
  have h := aeval_eq_of_mvpoly_lem_4 O.toSubring.subtype (fun i => (⟨y i, hy i⟩ : O.toSubring)) p
  have h2 : (O.toSubring.subtype ∘ fun i => (⟨y i, hy i⟩ : O.toSubring)) = y := rfl
  rw [h2] at h
  rw [h]
  exact (aeval (fun i => (⟨y i, hy i⟩ : O.toSubring)) p).2

theorem aux_eq_lem_7332 (Q : System) {L : Type} [Field L] (μ ν : L) (y : Fin Q.N → L) :
    Q.aux_sym_226 μ (Q.aux_sym_226 ν y) = Q.aux_sym_226 (μ * ν) y := by
  funext p
  simp only [System.aux_sym_226, mul_zpow]
  ring

theorem eq_of_ring_hom_lem_330 (Q : System) {K L : Type} [Field K] [Field L] (φ : K →+* L) (μ : K)
    (y : Fin Q.N → K) : φ ∘ Q.aux_sym_226 μ y = Q.aux_sym_226 (φ μ) (φ ∘ y) := by
  funext p
  simp [System.aux_sym_226, map_zpow₀]

theorem aux_eq_lem_15952 (Q : System) {L : Type} [Field L] (y : Fin Q.N → L) :
    Q.aux_sym_226 (1 : L) y = y := by
  funext p
  simp [System.aux_sym_226]

theorem of_alg_hom_aeval_lem (h_step_18817 : auxDef_1866) {Q : System} (h_step_4500 : Q.AuxNs263) {n : ℕ} {X : aux_sym_6047 n}
    (R : AuxNs465 X) {x : Fin Q.N → X.K} (aux_sym_2202 : Q.aux_decl_954 x) (h_step_42239 : Q.AuxNs55 x)
    (O : ValuationSubring R.Ω) (hQ : ∀ q : ℚ, (q : R.Ω) ∈ O) {a : X.K} (ha : a ≠ 0)
    (hw : O.valuation (R.u * algebraMap X.K R.Ω a) = 1) {z : Fin Q.r × (Fin Q.N → X.K)}
    (hz : z ∈ Q.aux_sym_4531 x) (hint : ∀ p, algebraMap X.K R.Ω (Q.aux_sym_226 a⁻¹ z.2 p) ∈ O) {l : Fin Q.q}
    (hδ : O.valuation (algebraMap X.K R.Ω (aeval (Q.aux_sym_226 a⁻¹ z.2) (Q.δ z.1 l))) = 1) :
    Q.aux_sym_8606 (Q.aux_decl_194 R x) O := by
  set ρ := algebraMap X.K R.Ω with hρ
  have hu0 : R.u ≠ 0 := R.free.ne_zero
  have hμ : ρ a⁻¹ ≠ 0 := by simp [ha]
  obtain ⟨h_step_10108, -, h3⟩ := h_step_18817 Q X.K R.Ω ρ x (ρ a⁻¹) h_step_4500 aux_sym_2202 hμ
  obtain ⟨-, h_step_44605, -⟩ := h3 h_step_42239
  have heq1 : Q.aux_sym_226 (ρ a⁻¹) (ρ ∘ z.2) = ρ ∘ Q.aux_sym_226 a⁻¹ z.2 := (eq_of_ring_hom_lem_330 Q ρ a⁻¹ z.2).symm
  have aux_sym_10234 : (z.1, ρ ∘ Q.aux_sym_226 a⁻¹ z.2) ∈ Q.aux_sym_4531 (Q.aux_sym_226 (ρ a⁻¹) (ρ ∘ x)) := by
    rw [h_step_44605, ← heq1]
    exact ⟨z, hz, rfl⟩
  have aux_sym_6200 : O.valuation (Q.W : R.Ω) = 1 := by
    have h_step_30850 : (Q.W : R.Ω) ≠ 0 := by exact_mod_cast h_step_4500.weights.1.ne'
    apply aux_lem_319 O _ _ h_step_30850
    · exact_mod_cast hQ (Q.W : ℚ)
    · simpa using hQ ((Q.W : ℚ)⁻¹)
  obtain ⟨-, hunit⟩ := h_step_4500.unit R.Ω _ O h_step_10108 aux_sym_6200 _ aux_sym_10234 (fun p => hint p)
    ⟨l, by simpa [aeval_eq_of_mvpoly_lem_4] using hδ⟩
  obtain ⟨l', hl'⟩ := hunit _ hw
  obtain ⟨-, -, h_step_54981⟩ := h_step_18817 Q X.K R.Ω ρ x R.u h_step_4500 aux_sym_2202 hu0
  obtain ⟨-, h_step_20423, -⟩ := h_step_54981 h_step_42239
  have aux_sym_9897 : Q.aux_sym_226 (R.u * ρ a) (ρ ∘ Q.aux_sym_226 a⁻¹ z.2) = Q.aux_sym_226 R.u (ρ ∘ z.2) := by
    rw [← heq1, aux_eq_lem_7332, mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]
  refine ⟨(z.1, Q.aux_sym_226 R.u (ρ ∘ z.2)), ?_, ?_, l', ?_⟩
  · show _ ∈ Q.aux_sym_4531 (Q.aux_sym_226 R.u (ρ ∘ x))
    rw [h_step_20423]
    exact ⟨z, hz, rfl⟩
  · intro p
    show Q.aux_sym_226 R.u (ρ ∘ z.2) p ∈ O
    rw [← aux_sym_9897, ← ValuationSubring.valuation_le_one_iff]
    simp only [System.aux_sym_226]
    rw [map_mul, map_zpow₀, hw, one_zpow, one_mul, ValuationSubring.valuation_le_one_iff]
    exact hint p
  · show O.valuation (aeval (Q.aux_sym_226 R.u (ρ ∘ z.2)) (Q.δ z.1 l')) = 1
    rw [← aux_sym_9897]
    exact hl'

theorem aux_decl_872 {Q : System} {n : ℕ} {X : aux_sym_6047 n} (R : AuxNs465 X) (x : Fin Q.N → X.K) {a : X.K}
    (ha : a ≠ 0) (S : Set X.K) (hS : ∀ p, Q.aux_sym_226 a⁻¹ x p ∈ S) : ∀ y ∈ gen (Q.aux_decl_194 R x),
      y ∈ Subfield.closure (insert (R.u * algebraMap X.K R.Ω a) (algebraMap X.K R.Ω '' S)) := by
  intro y hy
  rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hy
  refine (Subfield.closure_le.2 ?_) hy
  have ha' : algebraMap X.K R.Ω a ≠ 0 := by simpa using ha
  rintro _ (⟨q, rfl⟩ | ⟨p, rfl⟩)
  · rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  · set T := insert (R.u * algebraMap X.K R.Ω a) (algebraMap X.K R.Ω '' S) with hT
    have hmem := Subfield.mul_mem (Subfield.closure T)
      (Subfield.zpow_mem (Subfield.closure T)
        (Subfield.subset_closure (Set.mem_insert _ _)) (Q.wt p))
      (Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (hS p))))
    rw [SetLike.mem_coe]
    convert hmem using 1
    simp only [System.aux_decl_194, System.aux_sym_226, Function.comp_apply, map_mul, map_zpow₀, map_inv₀,
      mul_zpow, inv_zpow]
    field_simp

end AuxNs4095

theorem AuxNs4095 : auxDef_5725 := by
  intro h_step_23605 h_step_21586 h_step_11989 h_step_42902 h_step_54029 h_step_17245 h_step_18817 h_step_41740 Q n c j X x h_step_4500 h_step_5138 h_step_16704
  obtain ⟨R⟩ := h_step_21586 n X
  have h_step_16026 := h_step_16704
  obtain ⟨aux_sym_2202, h_step_42239, -, ⟨p₀, h_step_2360, h_step_16757⟩, -⟩ := h_step_16026
  set ρ := algebraMap X.K R.Ω with hρ
  set J := j * Q.aux_sym_217 c with aux_sym_5952
  set M := j * Q.aux_sym_217 c + (n + 5) * Q.E + 1 with hM
  have hu0 : R.u ≠ 0 := R.free.ne_zero
  obtain ⟨h_step_30850, h_step_37448, hdisc⟩ := h_step_4500.weights
  obtain ⟨f, h_step_15535, aux_sym_706, h_step_24803⟩ := h_step_41740 Q n c j (n + 5) X R x h_step_4500 h_step_5138 h_step_16704
  obtain ⟨h_step_22047, h_step_7883, h_step_16821⟩ := h_step_18817 Q X.K R.Ω ρ x R.u h_step_4500 aux_sym_2202 hu0
  obtain ⟨-, -, h_step_53284⟩ := h_step_16821 h_step_42239
  have hcone : Q.aux_decl_194 R x = Q.aux_sym_226 R.u (ρ ∘ x) := rfl
  have h_step_13362 : Q.pow x p₀ = 1 := by simp [System.pow, h_step_2360, h_step_16757]
  set g := R.u ^ (J + (n + 5) * Q.W) * f with hg
  have h_step_20551 : ∀ O : ValuationSubring R.Ω, (∀ a, ρ a ∈ O) →
      (R.u ∈ O → g ∈ O) ∧ (R.u ∉ O → g / R.u ^ ((n + 3) * Q.W) ∈ O) := by
    intro O hO
    have hQ : ∀ q : ℚ, (q : R.Ω) ∈ O := fun q => by simpa using hO q
    obtain ⟨ξ, -, h_step_53878, hξ⟩ := h_step_24803 O hQ
    obtain ⟨l, hl⟩ := aux_sym_2202.2
    have hbase := (h_step_4500.point X.K x aux_sym_2202).1
    have hδ1 : O.valuation (ρ (aeval x (Q.δ Q.base l))) = 1 :=
      AuxNs4095.aux_lem_319 O (hO _) (by rw [← map_inv₀]; exact hO _) ((map_ne_zero ρ).2 hl)
    have h_step_47016 : auxDef_13294 R.D ξ ∈ O := by
      refine h_step_54029 n X R O ξ hO (fun hu1 => h_step_53878 ?_)
      refine AuxNs4095.of_alg_hom_aeval_lem h_step_18817 h_step_4500 R aux_sym_2202 h_step_42239 O hQ one_ne_zero (by simp [hu1]) hbase
        (fun p => hO _) (l := l) ?_
      rw [inv_one, AuxNs4095.aux_eq_lem_15952]
      exact hδ1
    have h_step_24503 : Q.AuxNs1162 x (O.comap ρ) 1 := by
      refine h_step_4500.below X.K x _ aux_sym_2202 (fun q => ValuationSubring.mem_comap.2 (hO _))
        ⟨(Q.base, x), hbase, fun p => ValuationSubring.mem_comap.2 (hO _), l, ?_⟩
      exact AuxNs4095.aux_lem_319 _ (ValuationSubring.mem_comap.2 (hO _))
        (ValuationSubring.mem_comap.2 (hO _)) hl
    have h_step_53770 : Q.AuxNs1162 (Q.aux_decl_194 R x) O R.u := by
      have h := h_step_53284 O 1 h_step_24503
      rw [map_one, mul_one] at h
      exact h
    have hΛ : O.valuation (auxDef_13294 R.D ξ) ≤ 1 := (O.valuation_le_one_iff _).2 h_step_47016
    have hpc : ∀ q, O.valuation (Q.pow (Q.aux_decl_194 R x) q) ≤ O.valuation R.u ^ Q.W := by
      intro q
      rw [hcone, h_step_7883, map_mul, map_pow]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hO _))
    have hg1 : ∀ B, 1 ≤ B → (∀ q, O.valuation (Q.pow (Q.aux_decl_194 R x) q) ≤ B) →
        O.valuation g ≤ B ^ (n + 3) := by
      intro B hB1 h_step_5568
      have h := hξ R.u h_step_53770 B hB1 h_step_5568 p₀
      have aux_sym_8526 : R.u ^ J * (Q.pow (Q.aux_decl_194 R x) p₀ ^ (n + 5) * f) = g := by
        rw [hcone, h_step_7883, h_step_13362, map_one, mul_one, hg]
        ring
      rw [aux_sym_8526] at h
      exact le_trans h (mul_le_of_le_one_right' (pow_le_one' hΛ _))
    constructor
    · intro hu
      have hu1 : O.valuation R.u ≤ 1 := (O.valuation_le_one_iff _).2 hu
      have h := hg1 1 le_rfl (fun q => le_trans (hpc q) (pow_le_one' hu1 _))
      rw [one_pow] at h
      exact (O.valuation_le_one_iff _).1 h
    · intro hu
      have hu1 : 1 ≤ O.valuation R.u :=
        le_of_lt (lt_of_not_ge (fun h => hu ((O.valuation_le_one_iff _).1 h)))
      have h := hg1 (O.valuation R.u ^ Q.W) (one_le_pow_of_one_le' hu1 _) hpc
      rw [← pow_mul, ← map_pow, mul_comm Q.W (n + 3)] at h
      obtain ⟨t, ht⟩ := (ValuationSubring.valuation_le_iff O _ _).1 h
      rw [← ht, mul_div_cancel_right₀ _ (pow_ne_zero _ hu0)]
      exact t.2
  obtain ⟨P, hPdeg, h_step_38128⟩ := (h_step_17245 X.K R.Ω R.u R.free).2 R.top g ((n + 3) * Q.W) h_step_20551
  have hg0 : g ≠ 0 := mul_ne_zero (pow_ne_zero _ hu0) aux_sym_706
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at h_step_38128
    exact hg0 h_step_38128.symm
  set i' := P.natDegree with hi'
  set cc := P.leadingCoeff with hcc
  have h_step_37600 : cc ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP0
  have h_step_51845 : i' ≤ (n + 3) * Q.W := hPdeg
  set i := (n + 3) * Q.W - i' with hi
  have hii : i + i' = (n + 3) * Q.W := Nat.sub_add_cancel h_step_51845
  have aux_sym_6778 : ∀ a : X.K, a ≠ 0 → Transcendental X.K (R.u * ρ a) := by
    intro a ha
    have h := R.free.aeval (Polynomial.C a * Polynomial.X)
      (by rw [Polynomial.natDegree_C_mul_X a ha]; norm_num)
      (by rw [Polynomial.leadingCoeff_C_mul_X]; exact mem_nonZeroDivisors_of_ne_zero ha)
    have he : Polynomial.aeval R.u (Polynomial.C a * Polynomial.X) = R.u * ρ a := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm]
    rwa [he] at h
  have hres : ∀ a : X.K, a ≠ 0 →
      Polynomial.aeval (R.u * ρ a) (P.comp (Polynomial.C a⁻¹ * Polynomial.X)) = g := by
    intro a ha
    have ha' : ρ a ≠ 0 := (map_ne_zero ρ).2 ha
    rw [Polynomial.aeval_comp]
    have h : Polynomial.aeval (R.u * ρ a) (Polynomial.C a⁻¹ * Polynomial.X) = R.u := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show ρ a⁻¹ * (R.u * ρ a) = R.u
      rw [map_inv₀]
      field_simp
    rw [h, h_step_38128]
  have core : ∀ (a : X.K) (O' : ValuationSubring R.Ω), a ≠ 0 → (∀ q : ℚ, (q : R.Ω) ∈ O') →
      AuxNs4021 X.K O' (R.u * ρ a) → Q.AuxNs1162 (Q.aux_decl_194 R x) O' (R.u * ρ a) → ∀ p p',
      ∃ ξ : Fin (n + 1) → R.Ω, (∀ i, ξ i ∈ gen (Q.aux_decl_194 R x)) ∧
        (Q.aux_sym_8606 (Q.aux_decl_194 R x) O' → ∀ i, O'.valuation (ξ i) = 1) ∧
        O'.valuation (ρ (Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W)) ≤
          O'.valuation (auxDef_13294 R.D ξ) ^ (M * Q.W) := by
    intro a O' ha hQ' hG hB p p'
    obtain ⟨ξ, h_step_25785, h_step_53878, hξ⟩ := h_step_24803 O' hQ'
    refine ⟨ξ, h_step_25785, h_step_53878, ?_⟩
    have : Nonempty (Fin Q.N) := ⟨p₀⟩
    obtain ⟨aux_sym_6886, hps⟩ := Finite.exists_max (fun p => O'.valuation (ρ (Q.pow x p)))
    set Y := O'.valuation (ρ (Q.pow x aux_sym_6886)) with hY
    have h_step_40752 : 1 ≤ Y := by
      have h := hps p₀
      rw [h_step_13362, map_one, map_one] at h
      exact h
    have hw1 : O'.valuation (R.u * ρ a) = 1 := hG.1
    set B := O'.valuation (Q.pow (Q.aux_decl_194 R x) aux_sym_6886) with h_step_14542
    have h_step_54538 : O'.valuation (ρ (a ^ Q.W)) * B = Y := by
      rw [h_step_14542, hcone, h_step_7883, ← map_mul]
      have he : ρ (a ^ Q.W) * (R.u ^ Q.W * ρ (Q.pow x aux_sym_6886)) =
          (R.u * ρ a) ^ Q.W * ρ (Q.pow x aux_sym_6886) := by
        rw [map_pow]
        ring
      rw [he, map_mul, map_pow, hw1, one_pow, one_mul]
    have h_step_5568 : ∀ q, O'.valuation (Q.pow (Q.aux_decl_194 R x) q) ≤ B := by
      intro q
      rw [h_step_14542, hcone, h_step_7883, h_step_7883, map_mul, map_mul]
      exact mul_le_mul_right (hps q) _
    have hB1 : 1 ≤ B := by
      obtain ⟨q, h_step_8192, hq⟩ := hB _ (h_step_4500.point R.Ω _ h_step_22047).1
      rw [map_zpow₀, hw1, one_zpow] at hq
      refine le_trans ?_ (h_step_5568 q)
      have aux_sym_2439 := hdisc q h_step_8192
      simp only [System.pow, aux_sym_2439, ↓reduceIte, map_pow]
      exact one_le_pow_of_one_le' hq _
    have h1 := hξ _ hB B hB1 h_step_5568 aux_sym_6886
    set Λ := O'.valuation (auxDef_13294 R.D ξ) with hΛ
    have h_step_16401 := hG.2 (P.comp (Polynomial.C a⁻¹ * Polynomial.X)) i'
    rw [hres a ha, Polynomial.comp_C_mul_X_coeff] at h_step_16401
    have h_step_36811 : (R.u * ρ a) ^ J * (Q.pow (Q.aux_decl_194 R x) aux_sym_6886 ^ (n + 5) * f) =
        ρ (a ^ J * Q.pow x aux_sym_6886 ^ (n + 5)) * g := by
      rw [hcone, h_step_7883, hg, map_mul, map_pow, map_pow]
      ring
    rw [h_step_36811, map_mul] at h1
    have h2 : O'.valuation (ρ (a ^ J * Q.pow x aux_sym_6886 ^ (n + 5))) *
        O'.valuation (ρ (P.coeff i' * a⁻¹ ^ i')) ≤ B ^ (n + 3) * Λ ^ M :=
      le_trans (mul_le_mul_right h_step_16401 _) h1
    have h3 := mul_le_mul_right h2 (O'.valuation (ρ (a ^ Q.W)) ^ (n + 3))
    set T := O'.valuation (ρ (a ^ (J + i) * cc)) with hT
    have h_step_2030 : (a ^ Q.W) ^ (n + 3) * a⁻¹ ^ i' = a ^ i := by
      rw [← pow_mul, show Q.W * (n + 3) = i + i' by rw [hii]; ring, pow_add, mul_assoc, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]
    have h_step_16731 : (a ^ Q.W) ^ (n + 3) * ((a ^ J * Q.pow x aux_sym_6886 ^ (n + 5)) * (P.coeff i' * a⁻¹ ^ i')) =
        Q.pow x aux_sym_6886 ^ (n + 3) * (Q.pow x aux_sym_6886 ^ 2 * (a ^ (J + i) * cc)) := by
      calc _ = Q.pow x aux_sym_6886 ^ (n + 5) * a ^ J * P.coeff i' * ((a ^ Q.W) ^ (n + 3) * a⁻¹ ^ i') := by
            ring
        _ = _ := by
            rw [h_step_2030, hcc, Polynomial.leadingCoeff]
            ring
    have hL : O'.valuation (ρ (a ^ Q.W)) ^ (n + 3) *
        (O'.valuation (ρ (a ^ J * Q.pow x aux_sym_6886 ^ (n + 5))) *
        O'.valuation (ρ (P.coeff i' * a⁻¹ ^ i'))) = Y ^ (n + 3) * (Y ^ 2 * T) := by
      have h := congrArg (fun t => O'.valuation (ρ t)) h_step_16731
      simp only [map_mul, map_pow] at h
      simp only [hY, hT, map_mul, map_pow]
      exact h
    have hR : O'.valuation (ρ (a ^ Q.W)) ^ (n + 3) * (B ^ (n + 3) * Λ ^ M) =
        Y ^ (n + 3) * Λ ^ M := by
      rw [← mul_assoc, ← mul_pow, h_step_54538]
    rw [hL, hR] at h3
    have h_step_48149 : 0 < Y ^ (n + 3) := pow_pos (lt_of_lt_of_le zero_lt_one h_step_40752) _
    have h4 : Y ^ 2 * T ≤ Λ ^ M := (mul_le_mul_iff_of_pos_left h_step_48149).1 h3
    have aux_sym_2708 : T ≤ Λ ^ M := le_trans (le_mul_of_one_le_left' (one_le_pow_of_one_le' h_step_40752 2)) h4
    have h_step_37635 : Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W =
        Q.pow x p * Q.pow x p' * (a ^ (J + i) * cc) * (a ^ (J + i) * cc) ^ (Q.W - 1) := by
      rw [mul_assoc _ (a ^ (J + i) * cc), mul_pow_sub_one h_step_30850.ne', mul_pow, ← pow_mul, mul_assoc]
    rw [h_step_37635, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, map_mul, map_pow, ← hT]
    calc _ ≤ (Y * Y * T) * (Λ ^ M) ^ (Q.W - 1) :=
          mul_le_mul' (mul_le_mul_left (mul_le_mul' (hps p) (hps p')) _) (pow_le_pow_left' aux_sym_2708 _)
      _ ≤ Λ ^ M * (Λ ^ M) ^ (Q.W - 1) := by
          refine mul_le_mul_left ?_ _
          exact (by rw [sq] : Y * Y * T = Y ^ 2 * T).trans_le h4
      _ = Λ ^ (M * Q.W) := by rw [mul_pow_sub_one h_step_30850.ne', ← pow_mul]
  refine ⟨i, cc ^ Q.W, Nat.sub_le _ _, pow_ne_zero _ h_step_37600, ?_, ?_⟩
  · intro a ha
    set K0 := gen (Q.aux_sym_226 a⁻¹ x) with hK0
    have hmem : ∀ p, Q.aux_sym_226 a⁻¹ x p ∈ (K0.toSubfield : Set X.K) :=
      fun p => IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
    have hd : ((Q.wt p₀).toNat : ℤ) = Q.wt p₀ := Int.toNat_of_nonneg h_step_2360.le
    set d := (Q.wt p₀).toNat with h_step_12493
    have h_step_9116 : d ∣ Q.W := by
      have h := h_step_37448 p₀ h_step_2360.ne'
      rw [← hd] at h
      exact Int.natCast_dvd_natCast.1 h
    have h_step_31047 : Q.W ∣ J := dvd_mul_of_dvd_right (by unfold System.aux_sym_217; exact dvd_mul_right _ _) j
    have aux_sym_446 := AuxNs4095.aux_decl_872 R x ha _ hmem
    have hud : R.u ^ d ∈ gen (Q.aux_decl_194 R x) := by
      have h : Q.aux_decl_194 R x p₀ = R.u ^ d := by
        rw [hcone]
        simp only [System.aux_sym_226, Function.comp_apply, h_step_16757, map_one, mul_one]
        rw [← hd, zpow_natCast]
      rw [← h]
      exact IntermediateField.subset_adjoin _ _ ⟨p₀, rfl⟩
    have h_step_33229 : R.u ^ (J + (n + 5) * Q.W) ∈ gen (Q.aux_decl_194 R x) := by
      obtain ⟨m, hm⟩ : d ∣ J + (n + 5) * Q.W :=
        dvd_add (h_step_9116.trans h_step_31047) (dvd_mul_of_dvd_right h_step_9116 _)
      rw [hm, pow_mul]
      exact pow_mem hud _
    have hg' : g ∈ Subfield.closure (insert (R.u * ρ a) (ρ '' (K0.toSubfield : Set X.K))) :=
      Subfield.mul_mem _ (aux_sym_446 _ h_step_33229) (aux_sym_446 _ h_step_15535)
    have aux_sym_8282 := (h_step_17245 X.K R.Ω _ (aux_sym_6778 a ha)).1 K0.toSubfield _
      (by rw [hres a ha]; exact hg') i'
    rw [Polynomial.comp_C_mul_X_coeff, IntermediateField.mem_toSubfield] at aux_sym_8282
    have aux_sym_5150 : a ^ d ∈ K0 := by
      have h : (a ^ d)⁻¹ ∈ K0 := by
        have h := hmem p₀
        simp only [System.aux_sym_226, h_step_16757, mul_one, ← hd, zpow_natCast, inv_pow] at h
        exact h
      have h2 := K0.inv_mem h
      rwa [inv_inv] at h2
    have h_step_24638 : a ^ Q.W ∈ K0 := by
      obtain ⟨m, hm⟩ := h_step_9116
      rw [hm, pow_mul]
      exact pow_mem aux_sym_5150 _
    have he : cc ^ Q.W = (P.coeff i' * a⁻¹ ^ i') ^ Q.W * (a ^ Q.W) ^ i' := by
      rw [hcc, Polynomial.leadingCoeff, mul_pow, mul_assoc, ← pow_mul, ← pow_mul, inv_pow,
        mul_comm i' Q.W, inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
    rw [he]
    exact mul_mem (pow_mem aux_sym_8282 _) (pow_mem h_step_24638 _)
  intro p p'
  refine ⟨?_, ?_⟩
  · intro O a ha h_step_48944 h_step_34869
    obtain ⟨O', hc, hG⟩ := h_step_11989 X.K R.Ω (R.u * ρ a) O (aux_sym_6778 a ha)
    have hQ' : ∀ q : ℚ, (q : R.Ω) ∈ O' := by
      intro q
      have h : (q : X.K) ∈ O'.comap ρ := by
        rw [hc]
        simpa using h_step_48944.1 q
      simpa using ValuationSubring.mem_comap.1 h
    have hB : Q.AuxNs1162 (Q.aux_decl_194 R x) O' (R.u * ρ a) := h_step_53284 O' a (by rw [hc]; exact h_step_34869)
    obtain ⟨ξ, h_step_25785, -, hξ⟩ := core a O' ha hQ' hG hB p p'
    obtain ⟨u, u'', -, hF⟩ := h_step_42902 n X X (RingHom.id _) R a O' (by simp) ha hG
      (by rw [RingHom.comp_id, hc]; exact h_step_48944)
    have h_step_47016 := (hF ξ (fun k => by
      have h := AuxNs4095.aux_decl_872 R x ha Set.univ (fun _ => trivial) _ (h_step_25785 k)
      simpa [Set.image_univ] using h)).1
    refine ⟨u, ?_⟩
    have h : O'.valuation (ρ (Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W)) ≤
        O'.valuation (ρ (auxDef_13294 X.D u)) ^ (M * Q.W) :=
      le_trans hξ (pow_le_pow_left' (by simpa using h_step_47016) _)
    show O.valuation _ ≤ O.valuation _ ^ _
    rw [← hc, ← map_pow, AuxNs4095.aux_iff_lem_597]
    simpa [map_pow] using h
  · intro Y ι a z l x' z' b aux_sym_1388 hb O h_step_48944 h_step_44625
    obtain ⟨h_step_29995, ha, hz, hx', hz', aux_sym_6035⟩ := aux_sym_1388
    obtain ⟨aux_sym_3143, h_step_33471⟩ := ((h_step_23605 n X).1 Y ι h_step_29995).2.2.2 O
    obtain ⟨O', hc, hG⟩ := h_step_11989 X.K R.Ω (R.u * ρ a) aux_sym_3143 (aux_sym_6778 a ha)
    have hcomp : O'.comap (ρ.comp ι) = O := by rw [← ValuationSubring.comap_comap, hc, h_step_33471]
    have h_step_49015 : ∀ y : Y.K, y ∈ O → ρ (ι y) ∈ O' := by
      intro y hy
      rw [← hcomp] at hy
      exact ValuationSubring.mem_comap.1 hy
    have hQ' : ∀ q : ℚ, (q : R.Ω) ∈ O' := fun q => by simpa using h_step_49015 _ (h_step_44625.1 q)
    have h_step_21214 : ∀ p, z' p ∈ O := fun p => by simpa using h_step_44625.2 p.succ
    have h_step_31048 : (aeval z' (Q.δ z.1 l))⁻¹ ∈ O := by simpa using h_step_44625.2 0
    have h_step_8204 : aeval z' (Q.δ z.1 l) ∈ O := AuxNs4095.aux_sym_8037 O (Q.δ z.1 l) h_step_21214
    have h_step_43395 : Q.aux_sym_226 a⁻¹ z.2 = ι ∘ z' := hz'.symm
    have aux_sym_4939 : Q.aux_sym_8606 (Q.aux_decl_194 R x) O' := by
      refine AuxNs4095.of_alg_hom_aeval_lem h_step_18817 h_step_4500 R aux_sym_2202 h_step_42239 O' hQ' ha hG.1 hz (l := l) ?_ ?_
      · intro q
        rw [h_step_43395]
        exact h_step_49015 _ (h_step_21214 q)
      · rw [h_step_43395, AuxNs4095.aeval_eq_of_mvpoly_lem_4]
        refine AuxNs4095.aux_lem_319 O' (h_step_49015 _ h_step_8204) ?_ ?_
        · rw [← map_inv₀, ← map_inv₀]
          exact h_step_49015 _ h_step_31048
        · exact (map_ne_zero _).2 ((map_ne_zero _).2 aux_sym_6035)
    have hB1 := h_step_4500.below R.Ω _ O' h_step_22047 hQ' aux_sym_4939
    have hB : Q.AuxNs1162 (Q.aux_decl_194 R x) O' (R.u * ρ a) := by
      intro w hw
      obtain ⟨q, hq, h⟩ := hB1 w hw
      refine ⟨q, hq, ?_⟩
      rw [map_zpow₀, hG.1]
      rw [map_zpow₀, map_one] at h
      exact h
    obtain ⟨ξ, h_step_25785, h_step_53878, hξ⟩ := core a O' ha hQ' hG hB p p'
    obtain ⟨u, u', hu', hF⟩ := h_step_42902 n X Y ι R a O' h_step_29995 ha hG (by rw [hcomp]; exact h_step_48944)
    have h_step_47016 := (hF ξ (fun k => by
      have h := AuxNs4095.aux_decl_872 R x ha (Set.range ι)
        (fun q => ⟨x' q, congrFun hx' q⟩) _ (h_step_25785 k)
      rwa [← Set.range_comp] at h)).2 (h_step_53878 aux_sym_4939)
    refine ⟨u', fun k => ?_, ?_⟩
    · have h := hu' k
      rw [← hcomp]
      apply le_antisymm
      · rw [← (ValuationSubring.valuation _).map_one, AuxNs4095.aux_iff_lem_597]
        simpa using h.le
      · rw [← (ValuationSubring.valuation _).map_one, AuxNs4095.aux_iff_lem_597]
        simpa using h.ge
    · have h : O'.valuation (ρ (ι b)) ≤ O'.valuation (ρ (ι (auxDef_13294 Y.D u'))) ^ (M * Q.W) := by
        rw [hb]
        exact le_trans hξ (pow_le_pow_left' h_step_47016 _)
      show O.valuation _ ≤ O.valuation _ ^ _
      rw [← hcomp, ← map_pow, AuxNs4095.aux_iff_lem_597]
      simpa [map_pow] using h

end aux_sym_5167.aux_sym_7962.Cone
