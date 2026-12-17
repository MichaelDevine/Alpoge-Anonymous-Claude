import Proofs.NumberField.NumberFieldPlaceFinrank67
import Proofs.Topology.TendstoNhdsFilter20
import Proofs.Measure.MeasureIntegralTendstoEq3
import Proofs.Measure.MeasureFilterContinuousEq
import Proofs.Measure.MeasureInnerProdTendstoLe
import Proofs.NumberField.NumberFieldNnrealDefs
import Proofs.Measure.MeasureDetPrimeNe
import Proofs.Measure.MeasureFilterDistEqZero2

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355

namespace AuxNs286
theorem aux_eq_lem_4237 {L : Type*} [aux_sym_7861 L] (u w : aux_sym_6440 L) : (u ⊞₂ w).aux_sym_2728 = u.aux_sym_2728 ⊞₂ w.aux_sym_2728 := by
  symm
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494,
    aux_sym_6440.aux_eq_lem_752, aux_sym_6440.aux_eq_lem_2289, neg_add_rev]

theorem aux_le_lem_704 {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by
  nlinarith [sq_nonneg (D - s)]

variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)
theorem dist_le_lem_355 {x x' : aux_sym_6440 𝔏} {c : ℝ} (h : v.b x' (v.aux_sym_344 x) - aux_sym_6129 x.aux_sym_2728 x'.aux_sym_2728 ≤ c)
    (h' : v.b x (v.aux_sym_344 x') - aux_sym_6129 x'.aux_sym_2728 x.aux_sym_2728 ≤ c) :
    dist x.aux_sym_2728 x'.aux_sym_2728 ^ 2 - 6 * c - 4 * (aux_sym_2804 x.aux_sym_2728 * √c) ≤ dist (v.aux_sym_344 x) (v.aux_sym_344 x') ^ 2 := by
  have short : ∀ y z, dist (v.aux_sym_344 y) (v.aux_sym_344 z) ≤ dist y.aux_sym_2728 z.aux_sym_2728 := fun y z => (v.dist_nnreal_eq_zero_lem y z).1
  have two : (x ⊞₂ (2 : ℝ≥0) • x').aux_sym_2728 = x.aux_sym_2728 ⊞₂ (2 : ℝ≥0) • x'.aux_sym_2728 := by
    rw [aux_eq_lem_4237, aux_sym_6440.eq_of_nnreal_lem_268]
  have h_step_46832 : aux_sym_6129 x.aux_sym_2728 x'.aux_sym_2728 + 2 * aux_sym_2804 x'.aux_sym_2728 ^ 2 ≤ aux_sym_6129 x'.aux_sym_2728 (x.aux_sym_2728 ⊞₂ (2 : ℝ≥0) • x'.aux_sym_2728) := by
    have := aux_lem_27896 x'.aux_sym_2728 x.aux_sym_2728 ((2 : ℝ≥0) • x'.aux_sym_2728)
    rwa [eq_of_nnreal_lem_359, aux_sym_2604, aux_sym_876, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.aux_sym_344 (x ⊞₂ x')) (v.aux_sym_344 x) ≤ aux_sym_2804 x'.aux_sym_2728 := E.AuxNs124.dist_le_lem_174 v x x'
  have d₁₂ : dist (v.aux_sym_344 (x ⊞₂ x')) (v.aux_sym_344 (x ⊞₂ (2 : ℝ≥0) • x')) ≤ aux_sym_2804 x'.aux_sym_2728 := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.aux_sym_2728 = x'.aux_sym_2728 ⊞₂ x'.aux_sym_2728 := by
      simpa only [one_smul, one_add_one_eq_two] using (aux_sym_2792 1 1 x'.aux_sym_2728).symm
    rw [two, aux_eq_lem_4237, e]
    simpa only [dist_self, zero_add, dist_eq_lem_127] using dist_lem_19 x.aux_sym_2728 x'.aux_sym_2728 x.aux_sym_2728
        (x'.aux_sym_2728 ⊞₂ x'.aux_sym_2728)
  have h_step_14432 : aux_sym_2804 x'.aux_sym_2728 ^ 2 - 2 * (c / 2) ≤
      (dist (v.aux_sym_344 x) (v.aux_sym_344 (x ⊞₂ (2 : ℝ≥0) • x')) / 2) ^ 2 := by
    refine aux_le_lem_704 ?_
    have aux_sym_10973 := (abs_le.1 (E.AuxNs124.dist_le_lem_233 v x' (v.aux_sym_344 x) (v.aux_sym_344 (x ⊞₂ (2 : ℝ≥0) • x')))).1
    have low := (v.dist_eq_zero_lem_4 x' (x ⊞₂ (2 : ℝ≥0) • x')).1
    rw [two] at low
    linarith
  have aux_sym_3679 : dist (v.aux_sym_344 (x ⊞₂ x')) (mid (v.aux_sym_344 x) (v.aux_sym_344 (x ⊞₂ (2 : ℝ≥0) • x'))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((dist_le_lem_113 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have aux_sym_3399 : aux_sym_2804 x.aux_sym_2728 ^ 2 - 2 * (c + aux_sym_2804 x.aux_sym_2728 * √c) ≤
      dist (v.aux_sym_344 x') (mid (v.aux_sym_344 x) (v.aux_sym_344 (x ⊞₂ (2 : ℝ≥0) • x'))) ^ 2 := by
    refine aux_le_lem_704 ?_
    have aux_sym_10973 := (abs_le.1 (E.AuxNs124.dist_le_lem_233 v x (v.aux_sym_344 x') (v.aux_sym_344 (x ⊞₂ x')))).1
    have low := (v.dist_eq_zero_lem_4 x (x ⊞₂ x')).1
    have sup := aux_lem_27896 x.aux_sym_2728 x.aux_sym_2728 x'.aux_sym_2728
    have aux_sym_9805 := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.aux_sym_344 x') (v.aux_sym_344 (x ⊞₂ x')) _).trans
      (add_le_add le_rfl aux_sym_3679)) (aux_sym_6881 x.aux_sym_2728)
    rw [aux_eq_lem_4237] at low
    rw [aux_sym_2604] at sup
    rw [aux_sym_876] at h'
    linarith
  have side : dist (v.aux_sym_344 x') (v.aux_sym_344 (x ⊞₂ (2 : ℝ≥0) • x')) ^ 2 ≤
      aux_sym_2804 x.aux_sym_2728 ^ 2 + aux_sym_2804 x'.aux_sym_2728 ^ 2 + 2 * aux_sym_6129 x.aux_sym_2728 x'.aux_sym_2728 := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, dist_lem, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, NNReal.coe_ofNat]
    linarith
  have cn := dist_le_lem_113 (v.aux_sym_344 x) (v.aux_sym_344 (x ⊞₂ (2 : ℝ≥0) • x')) (v.aux_sym_344 x')
  rw [dist_lem, dist_comm]
  linarith
end AuxNs286

theorem aux_lem_8518 : auxDef_11484 := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.dist_eq_zero_lem_4 x x').1)
      (aux_sym_876 x.aux_sym_2728 x'.aux_sym_2728 ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')).aux_sym_2728 = mid x.aux_sym_2728 x'.aux_sym_2728 := by
    rw [aux_sym_6440.eq_of_nnreal_lem_268, AuxNs286.aux_eq_lem_4237, nnreal_eq_lem_27, one_div]
  have aux_sym_8482 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.aux_sym_344 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.aux_sym_344 x) ≤ 1 / 2 * dist x.aux_sym_2728 x'.aux_sym_2728 := by
    refine (v.dist_nnreal_eq_zero_lem _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, dist_eq_lem_81 _ _ aux_sym_8482]
  have d₂ : dist (v.aux_sym_344 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.aux_sym_344 x') ≤ (1 - 1 / 2) * dist x.aux_sym_2728 x'.aux_sym_2728 := by
    refine (v.dist_nnreal_eq_zero_lem _ _).1.trans_eq ?_
    rw [mean, mid, dist_eq_lem_7 _ _ aux_sym_8482]
  have aux_sym_3679 : dist (v.aux_sym_344 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.aux_sym_344 x) (v.aux_sym_344 x')) ≤
      √(2 * c + aux_sym_2804 x.aux_sym_2728 * √c) := by
    refine Real.le_sqrt_of_sq_le ((dist_le_lem_113 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := AuxNs286.dist_le_lem_355 v h h'
    linarith
  have aux_sym_1205 := v.aux_sym_1938 T (v.aux_sym_344 x) (v.aux_sym_344 x') _ aux_sym_8482
  have aux_sym_10973 := (abs_le.1 (E.AuxNs124.dist_le_lem_233 v T (v.aux_sym_344 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')))
      (mid (v.aux_sym_344 x) (v.aux_sym_344 x')))).1
  have := mul_le_mul_of_nonneg_left aux_sym_3679 (aux_sym_6881 T.aux_sym_2728)
  rw [mid] at aux_sym_10973 this
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_349
open aux_sym_5167.E (auxDef_263 aux_sym_10349 auxDef_1178)

namespace AuxNs3463

variable {R 𝒜 𝒜' σ σ' : Type} [CommRing R]

theorem aux_lem_12658 {τ : Type} (Z : τ → auxDef_263) : aux_sym_10349 Z Z 0 := by
  simp [aux_sym_10349, aux_sym_1256.aux_sym_297]

theorem aux_lem_12453 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    aux_sym_7624 (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inl) w (aux_sym_3491 w w' ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim v 0, rfl⟩⟩, fun α v => ?_⟩
  simp [aux_sym_198, Fintype.sum_sum_type, aux_sym_3491]

theorem aux_lem_21963 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    aux_sym_7624 (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inr) w' (aux_sym_3491 w w' ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim 0 v, rfl⟩⟩, fun α v => ?_⟩
  simp [aux_sym_198, Fintype.sum_sum_type, aux_sym_3491]

theorem aux_lem_25871 {A : AuxStruct6} (P : A.aux_sym_7730) (w : σ → 𝒜 → A.AuxStruct4) (w' : σ' → 𝒜' → A.AuxStruct4)
    (hw : AuxNs6901 P w) (hw' : AuxNs6901 P w') : AuxNs6901 P (aux_sym_3491 w w') := by
  unfold AuxNs6901 AuxNs564 at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (aux_sym_1256.aux_sym_7932 (P.1 : ℕ))
    (aux_sym_1256.aux_sym_7932 (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, aux_sym_3491]

end AuxNs3463

theorem aux_lem_25182 : auxDef_11274 := by
  intro aux_sym_7429 aux_sym_10305 A n S P 𝒜 σ 𝒜' σ' _ _ _ _ _ _ _ _ Z Z' w w' a a' y y' e e' p t hP aux_sym_5944 hZ' h
    h' ht
  have hF := AuxNs3463.aux_lem_25871 P w w' h.1 h'.1
  have aux_sym_5343 : ∀ {τ : Type} [Fintype τ] (X : τ → auxDef_263), auxDef_1178 1 X = X :=
    fun X => funext fun _ => aux_sym_1256.AuxNs811.aux_eq_lem_11966 _
  have hl : S.AuxNs4076 P (Sum.elim Z Z') (aux_sym_3491 w w' ∘ Sum.inl) a y e p := by
    have := (aux_sym_10305 S P Z w a y e p hP h).carry (Sum.elim Z Z') (fun v => v ∘ Sum.inl) _ 1 0 aux_sym_5944
      (by rw [aux_sym_5343]; exact AuxNs3463.aux_lem_12658 Z) (AuxNs3463.aux_lem_12453 w w')
    simpa only [one_smul, sub_zero] using this
  have hr : S.AuxNs4076 P (Sum.elim Z Z') (aux_sym_3491 w w' ∘ Sum.inr) a' y' e' p := by
    have := (aux_sym_10305 S P Z' w' a' y' e' p hP h').carry (Sum.elim Z Z') (fun v => v ∘ Sum.inr) _ 1 0
      hZ' (by rw [aux_sym_5343]; exact AuxNs3463.aux_lem_12658 Z') (AuxNs3463.aux_lem_21963 w w')
    simpa only [one_smul, sub_zero] using this
  have hL : S.AuxNs4076 P (Sum.elim Z Z') (aux_sym_3491 w w') (aux_sym_3343 a (0 : σ' × Fin n → ℝ≥0)) y e
      p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((aux_sym_7429 S P (aux_sym_3491 w w') E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
      (fun _ _ => rfl) ?_).2]
    · exact hl.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · exact absurd ⟨α, rfl⟩ hx
      · rfl
  have hR : S.AuxNs4076 P (Sum.elim Z Z') (aux_sym_3491 w w') (aux_sym_3343 (0 : σ × Fin n → ℝ≥0) a') y'
      e' p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((aux_sym_7429 S P (aux_sym_3491 w w') E hP hF hE.1).sub Sum.inr _ a' Sum.inr_injective
      (fun _ _ => rfl) ?_).2]
    · exact hr.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · rfl
      · exact absurd ⟨α, rfl⟩ hx
  have hsum := (aux_sym_10305 S P _ _ _ y e p hP hL).box _ y' e' t hR ht
  have hw : aux_sym_3343 a (0 : σ' × Fin n → ℝ≥0) + aux_sym_3343 0 a' = aux_sym_3343 a a' := by
    funext x
    rcases x with ⟨α | α, j⟩ <;> simp [aux_sym_3343]
  rwa [hw] at hsum

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

end

namespace aux_sym_5167.aux_sym_10058.AuxNs4887

private theorem log_le_lem_786 {z : ℝ} (hz : 0 ≤ z) :
    z / 2 ≤ z - Real.log (aux_sym_1884.aux_sym_199 z) ∧
      z - Real.log (aux_sym_1884.aux_sym_199 z) ≤ z / 2 + Real.log 2 := by
  have hm : aux_sym_1884.aux_sym_199 z = ⌊Real.exp (z / 2)⌋₊ := rfl
  have hy0 : 0 < Real.exp (z / 2) := Real.exp_pos _
  have hy1 : 1 ≤ Real.exp (z / 2) := Real.one_le_exp (by positivity)
  have hm1 : (1 : ℝ) ≤ aux_sym_1884.aux_sym_199 z := by
    rw [hm]
    exact_mod_cast Nat.le_floor (by simpa using hy1)
  have h_step_28654 : (aux_sym_1884.aux_sym_199 z : ℝ) ≤ Real.exp (z / 2) := by
    rw [hm]
    exact Nat.floor_le hy0.le
  have h_step_50446 : Real.exp (z / 2) < aux_sym_1884.aux_sym_199 z + 1 := by
    rw [hm]
    exact Nat.lt_floor_add_one _
  have aux_sym_5417 : Real.log (Real.exp (z / 2)) = z / 2 := Real.log_exp _
  constructor
  · have := Real.log_le_log (by linarith) h_step_28654
    linarith
  · have h2 : Real.exp (z / 2) / 2 ≤ aux_sym_1884.aux_sym_199 z := by linarith
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_div hy0.ne' two_ne_zero] at this
    linarith

private theorem finset_card_le_lem_5 (x : ℝ) :
    ∀ (p : ℕ) (z : ℝ), (aux_sym_1884.aux_sym_10276 x p z).card ≤ 2 ^ p
  | 0, z => by simp [aux_sym_1884.aux_sym_10276]
  | p + 1, z => by
    simp only [aux_sym_1884.aux_sym_10276]
    rw [pow_succ, mul_two]
    exact (Finset.card_union_le _ _).trans
      (add_le_add (finset_card_le_lem_5 x p _) (finset_card_le_lem_5 x p _))

private theorem aux_le_lem_7584 {x : ℝ} (hx : 1 ≤ x) (p : ℕ) :
    ∀ z : ℝ, 0 ≤ z → ∀ z' ∈ aux_sym_1884.aux_sym_10276 x p z,
      z ≤ 2 ^ p * z' ∧ 2 ^ p * z' ≤ z + 6 * x * (2 ^ p - 1) := by
  induction p with
  | zero =>
    intro z _ z' hz'
    simp only [aux_sym_1884.aux_sym_10276, Finset.mem_singleton] at hz'
    subst hz'
    simp
  | succ p ih =>
    intro z hz z' hz'
    have step : ∀ w : ℝ, z / 2 ≤ w → w ≤ z / 2 + 3 * x → z' ∈ aux_sym_1884.aux_sym_10276 x p w →
        z ≤ 2 ^ (p + 1) * z' ∧ 2 ^ (p + 1) * z' ≤ z + 6 * x * (2 ^ (p + 1) - 1) := by
      intro w hw₁ hw₂ hw
      obtain ⟨h₁, h₂⟩ := ih w (by linarith) z' hw
      rw [pow_succ', mul_assoc]
      constructor <;> linarith
    simp only [aux_sym_1884.aux_sym_10276, Finset.mem_union] at hz'
    obtain ⟨h₁, h₂⟩ := log_le_lem_786 hz
    rcases hz' with hz' | hz'
    · exact step _ (by linarith) le_rfl hz'
    · exact step _ h₁ (by linarith [Real.log_two_lt_d9]) hz'

theorem aux_lem_2485 : auxDef_1623 := by
  intro x p z hx hz
  refine ⟨finset_card_le_lem_5 x p z, fun z' hz' => ?_⟩
  obtain ⟨h₁, h₂⟩ := aux_le_lem_7584 hx p z hz z' hz'
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · rw [div_le_iff₀ hp]
    linarith
  · calc z' = 2 ^ p * z' / 2 ^ p := by field_simp
      _ ≤ (z + 6 * x * 2 ^ p) / 2 ^ p := by gcongr; linarith
      _ = z / 2 ^ p + 6 * x := by field_simp

end aux_sym_5167.aux_sym_10058.AuxNs4887

section

open NumberField Module
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887

private theorem log_sum_le_of_finset_lem_31 (s : Finset Nat.Primes) {D : ℤ} (hD : D ≠ 0) :
    ((∑ P ∈ s, padicValInt P D : ℕ) : ℝ) * Real.log 2 ≤ Real.log |(D : ℝ)| := by
  have hdvd : (∏ P ∈ s, ((P : ℕ) : ℤ) ^ padicValInt P D) ∣ D := by
    refine Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => ?_) fun P _ => ?_
    · refine IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.2 ?_)
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes P.2 Q.2).2 fun h => hPQ (Subtype.ext h)
    · have := Fact.mk P.2
      exact padicValInt_dvd D
  have hle : (2 : ℤ) ^ (∑ P ∈ s, padicValInt P D) ≤ |D| := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun P _ => ?_).trans
      (Int.le_of_dvd (abs_pos.2 hD) ((dvd_abs _ _).2 hdvd))
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast P.2.two_le) _
  have hle' : (2 : ℝ) ^ (∑ P ∈ s, padicValInt P D) ≤ |(D : ℝ)| := by exact_mod_cast hle
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hle'

theorem aux_lem_2739 : auxDef_12208 := by
  intro h_step_8657 A n S₀ ξ aux_sym_8186 hκ cont
  obtain ⟨-, h_step_40890, -⟩ := h_step_8657 A.F
  choose s hs using h_step_40890
  have mem : ∀ P ∈ S₀.W.sigma s, P.1 ∈ S₀.W := fun P hP => (Finset.mem_sigma.1 hP).1
  refine ⟨
    { c₀ := 2000
      aux_sym_8186 := aux_sym_8186
      W := S₀.W.sigma s
      pmin := S₀.pmin
      aux_sym_8911 := S₀.aux_sym_8911
      hP := fun P hP => S₀.hP P.1 (mem P hP)
      lam := S₀.lam
      κ := S₀.κ'
      fld_2906 := hκ
      ζ := S₀.ζ'
      ξ := ξ
      cont := fun P hP => cont P.1 (mem P hP)
      aux_sym_4644 := S₀.aux_sym_4644
      aux_sym_9049 := S₀.aux_sym_9049
      η := S₀.η
      one_le := S₀.one_le
      fld_2681 := S₀.fld_2681 },
    { mem := mem
      card := ?_
      eq := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      zeta := rfl }⟩
  have hD := discr_ne_zero A.F
  have hsum : S₀.W.card * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ∑ P ∈ S₀.W, padicValInt P (discr A.F) :=
    calc S₀.W.card * finrank ℚ A.F = ∑ _P ∈ S₀.W, finrank ℚ A.F := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ S₀.W, ((s P).card + 2 * padicValInt P (discr A.F)) :=
          Finset.sum_le_sum fun P _ => hs P
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_sigma]
  have hsum' : (S₀.W.card : ℝ) * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have aux_sym_6589 := log_sum_le_of_finset_lem_31 S₀.W hD
  have hL : 0 ≤ Real.log |(discr A.F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs hD)
  have aux_sym_7560 := Real.log_two_gt_d9
  have hd : (0 : ℝ) < finrank ℚ A.F := Nat.cast_pos.2 finrank_pos
  have aux_sym_10642 : (0 : ℝ) ≤ ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [AuxNs218.card, AuxStruct6.dim, numberFieldFinrankLogDef_102]
  rw [mul_div_assoc', sub_le_iff_le_add, ← add_div, le_div_iff₀ hd]
  nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355

namespace AuxNs4321
section Weights
variable {n : ℕ} (j : Fin n)
theorem aux_le_lem_8165 (l : ℕ) : aux_sym_5807 (fun i => nnrealDef_161 j (false, i)) l = if l ≤ j then 1 else 0 := by
  rw [aux_sym_5807, Finset.sum_eq_single j (fun i _ h => by simp [nnrealDef_161, h]) (by simp)]
  simp [nnrealDef_161]
theorem sum_lt_lem_26 {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = j then f i else 0) = if 0 < (j : ℕ) then f (j - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n)
        (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp; omega))) (by simp),
      if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
theorem aux_le_lem_852 (l : ℕ) : aux_sym_5807 (fun i => nnrealDef_161 j (true, i)) l = if l + 1 ≤
    j then 1 else 0 := by
  rw [aux_sym_5807, Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 =
      j then (if l ≤ (i : ℕ) then 1 else 0) else 0)
    fun i _ => by simp only [nnrealDef_161, if_true]; split_ifs <;> rfl, sum_lt_lem_26 j fun i => if l ≤
                    i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
theorem aux_sym_10025 : aux_sym_437 (fun i => nnrealDef_161 j (false, i)) fun i =>
    nnrealDef_161 j (true, i) := fun l => by
  simp only [aux_le_lem_8165, aux_le_lem_852]
  refine ⟨?_, ?_, le_rfl⟩ <;> split_ifs <;> first | omega | simp
theorem aux_eq_lem_7075 (κ : ℝ) :
    AuxNs1028.aux_sym_127 n κ (fun i => nnrealDef_161 j (false, i)) - AuxNs1028.aux_sym_127 n κ
        (fun i => nnrealDef_161 j (true, i)) = κ := by
  rw [AuxNs1028.aux_sym_127, AuxNs1028.aux_sym_127, Finset.sum_eq_single j (fun i _ h => by simp [nnrealDef_161, h])
      (by simp),
    Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 =
        j then (((i : ℕ) : ℝ) + 1) * κ else 0)
      fun i _ => by simp only [nnrealDef_161, if_true]; split_ifs <;> simp, sum_lt_lem_26 j fun i =>
                      ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp [nnrealDef_161]
    ring
  · simp [nnrealDef_161, Nat.eq_zero_of_not_pos h]
theorem sum_le_lem_244 {A : AuxStruct6} (S : AuxNs218 A n) :
    S.κ ≤ aux_sym_1573 S (nnrealDef_161 j) 0 ^ 2 ∧ aux_sym_1573 S (nnrealDef_161 j) 0 ^ 2 ≤
        n * S.κ * (∑ q, (nnrealDef_161 j q : ℝ)) ^ 2 := by
  have aux_sym_5270 := S.fld_2906
  have aux_sym_6713 : ∀ x y, 0 ≤ aux_decl_156 Bool n S.κ x y := fun x y => by unfold aux_decl_156; split_ifs <;> positivity
  have g1 : ∀ x y, aux_decl_156 Bool n S.κ x y ≤ n * S.κ := fun x y => by
    unfold aux_decl_156
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ aux_sym_5270
      exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by have := x.2.2; omega)
    · positivity
  have t0 : ∀ x y, 0 ≤ (nnrealDef_161 j x : ℝ) * aux_decl_156 Bool n S.κ x y * nnrealDef_161 j y := fun x y =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (aux_sym_6713 x y)) (NNReal.coe_nonneg _)
  simp only [aux_sym_1573, aux_decl_973, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y)]
  constructor
  · refine le_trans ?_ ((Finset.single_le_sum (fun y _ => t0 (false, j) y)
        (Finset.mem_univ (false, j))).trans
      (Finset.single_le_sum (f := fun x => ∑ y,
          (nnrealDef_161 j x : ℝ) * aux_decl_156 Bool n S.κ x y * nnrealDef_161 j y)
        (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ (false, j))))
    simp only [nnrealDef_161, aux_decl_156, Bool.false_eq_true, if_false, if_true, NNReal.coe_one, one_mul,
        mul_one, min_self]
    exact le_mul_of_one_le_left aux_sym_5270 (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (g1 x y)
        (mul_nonneg (nnrealDef_161 j x).coe_nonneg (nnrealDef_161 j y).coe_nonneg)
    linarith
end Weights

def aux_sym_3472 {R 𝒜 : Type} [CommRing R] (w : 𝒜 → R) (s : R) : Bool → 𝒜 ⊕ 𝒜 → R :=
  fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => s * w l)
def shift {𝒜 : Type} (N : ℤ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 ⊕ 𝒜 → ℤ := Sum.elim (fun α => N * v (.inr α)) 0
def aux_sym_182 {K : ℕ} (v : Fin (K + 2)) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 2⁻¹

theorem aux_lem_26369 {R 𝒜 : Type} [CommRing R] [Fintype 𝒜] (w : 𝒜 → R) (N : ℤ) :
    aux_sym_7624 (fun v => v + shift N v) (aux_sym_3472 w 0) (aux_sym_3472 w N) := by
  refine ⟨⟨fun v v' => funext fun x => ?_, fun v => ⟨v + shift (-N) v, funext fun x => ?_⟩⟩,
      fun b v => ?_⟩
  · cases x <;> simp [shift]
    ring
  · cases x <;> simp [shift]
  · cases b <;> simp [aux_sym_198, aux_sym_3472, shift, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib,
        mul_left_comm, mul_assoc]
theorem matrix_lem_27 {A : AuxStruct6} {𝒜 : Type} (P : A.aux_sym_7730) (w : 𝒜 → A.AuxStruct4) (s : A.AuxStruct4) :
    (Matrix.of fun α l => P.2 (aux_sym_3472 w s α l)) =
      matrixDef_287 (fun _ : Unit => false) (fun _ => true) (P.2 s)
          (Matrix.of fun α l => P.2 (aux_sym_3472 w 0 α l)) := by
  ext b l : 1
  cases b <;> cases l <;> simp [aux_sym_3472, matrixDef_287]
theorem sum_lt_lem_17 {K : ℕ} (a b : ℝ) : ∑ v : Fin (K + 2), (if (v : ℕ) < 2 then a else b) =
    2 * a + K * b := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => if_neg (by simp)]
  simp
  ring
theorem sum_eq_lem_825 (K : ℕ) : ∑ v : Fin (K + 2), (aux_sym_182 v : ℝ) = 2 + K / 2 := by
  rw [Finset.sum_congr rfl (g := fun v : Fin (K + 2) => if (v : ℕ) < 2 then (1 : ℝ) else 2⁻¹)
    fun v _ => by unfold aux_sym_182; split_ifs <;> simp, sum_lt_lem_17]
  ring
theorem dist_sum_le_lem_9 (aux_sym_8482 : distNnrealDef_2) {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {K : ℕ}
    {u y z : Fin (K + 2) → X}
    {r ρ e : ℝ} (aux_sym_6612 : 0 < r) (he : 2 * e ≤ r) (hz : ∀ v, aux_sym_2804 (z v) = r) (hy : ∀ v, aux_sym_2804 (y v) = ρ)
    (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (aux_sym_182 v • y v) ≤ 2) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e) - K * e ^ 2 ≤ ∑ v, r * (r - dist (u v) (z v)) := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun v : Fin (K + 2) =>
    if (v : ℕ) < 2 then r * (ρ - 2 * e - 2) else r * (ρ / 2 - e ^ 2 / r - 2)) fun v _ => ?_)
  · rw [sum_lt_lem_17]
    field_simp
    ring
  · have aux_sym_9805 := dist_triangle (u v) (aux_sym_182 v • y v) (z v)
    have hu := hu v
    unfold aux_sym_182 at aux_sym_9805 hu
    split_ifs at aux_sym_9805 hu ⊢
    · have : ρ ≤ e + r := hy v ▸ (dist_triangle (y v) (z v) 0).trans (add_le_add (hd v) (hz v).le)
      rw [one_smul] at aux_sym_9805 hu
      exact mul_le_mul_of_nonneg_left (by linarith [hd v]) aux_sym_6612.le
    · have := aux_sym_8482 (y v) (z v) r e (hz v) (hd v) aux_sym_6612 he
      rw [hy v] at this
      exact mul_le_mul_of_nonneg_left (by linarith) aux_sym_6612.le
theorem aux_le_lem_10386 {h S k r e G lam κ₁ : ℝ} (h0 : 0 ≤ h) (aux_sym_5270 : 0 ≤ k) (e0 : 0 ≤ e) (aux_sym_1964 : 0 < lam)
    (hr : lam / 2 ≤ r)
    (hh : h ≤ k * (r + e)) (hG : (S - h) * r ≤ G) (aux_sym_4746 : 0 ≤ G) (aux_sym_10825 : G ≤ lam ^ 2 / 2)
    (hκ : G + e * lam ≤ κ₁) :
    h * (S - h) ≤ k * κ₁ := by
  rcases le_total (S - h) 0 with d | d
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 d).trans (mul_nonneg aux_sym_5270 (le_trans (by positivity) hκ))
  · have h₁ : S - h ≤ lam := le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hr d])
        (half_pos aux_sym_1964)
    have h₂ := mul_le_mul_of_nonneg_left h₁ e0
    calc h * (S - h) ≤ k * (r + e) * (S - h) := mul_le_mul_of_nonneg_right hh d
      _ = k * ((S - h) * r + e * (S - h)) := by ring
      _ ≤ k * κ₁ := mul_le_mul_of_nonneg_left (by linarith) aux_sym_5270
end AuxNs4321

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

end
