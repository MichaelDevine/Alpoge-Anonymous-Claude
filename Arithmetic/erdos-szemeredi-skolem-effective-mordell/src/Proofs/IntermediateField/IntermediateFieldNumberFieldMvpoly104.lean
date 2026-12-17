module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation64

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 Finset

namespace AuxNs4159
variable {F : Type} [Field F]

lemma aux_lem_21971 {K : Type} [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ} {H H' : ℝ} (hf : aux_sym_96 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    aux_sym_96 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, he⟩ := hf
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_14542.trans hg,
    fun i j => (h_step_17840 i j).trans hH, fun j => (h_step_4549 j).trans hH, he⟩

lemma aux_lem_20031 {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K} {P : F[X][X]} {y : K} {g : ℕ} {H H' : ℝ} (hS : AuxNs302 𝓑 P y g H)
    (hH : H ≤ H') : AuxNs302 𝓑 P y g H' where
  aux_sym_5632 := hS.aux_sym_5632
  model := hS.model
  degree := hS.degree
  height_le := hS.height_le.trans hH
  smooth := hS.smooth
  integral := hS.integral
  integral_inv := hS.integral_inv
  card_le := hS.card_le
  aux_sym_1636 := hS.aux_sym_1636
  basis := fun l => ⟨aux_lem_21971 (hS.basis l).1 le_rfl hH, aux_lem_21971 (hS.basis l).2 le_rfl hH⟩
  table := fun l l' a j => (hS.table l l' a j).trans hH

lemma aux_le_lem_9278 (w : AbsoluteValue F ℝ) (N : ℕ) : 1 ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) :=
  one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)

lemma aux_lem_585 {L : Type} [Field L] (z : AuxStruct13 L F) {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  have hab : a * b ∈ z.A := z.A.mul_mem ha hb
  simp only [AuxStruct13.val, ha, hb, hab, ↓reduceDIte]
  rw [← map_mul]; rfl

lemma aux_lem_517 {L : Type} [Field L] (z : AuxStruct13 L F) (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {a b : L}
    (ha : a ∈ z.A) (hb : b ∈ z.A) (aux_sym_989 : z.val b ≠ 0) : z.val (a / b) = z.val a / z.val b := by
  have aux_sym_6026 : b⁻¹ ∈ z.A := hinv b hb aux_sym_989
  have hb1 : z.val b * z.val b⁻¹ = 1 := by
    have aux_sym_8036 : b ≠ 0 := by
      rintro rfl; apply aux_sym_989; simp only [AuxStruct13.val, z.A.zero_mem, ↓reduceDIte]; exact map_zero z.φ
    rw [← aux_lem_585 z hb aux_sym_6026, mul_inv_cancel₀ aux_sym_8036]
    simp only [AuxStruct13.val, z.A.one_mem, ↓reduceDIte]
    exact map_one z.φ
  rw [div_eq_mul_inv, aux_lem_585 z ha aux_sym_6026, div_eq_mul_inv, eq_inv_of_mul_eq_one_right hb1]

lemma sum_prod_lem_29 {M A : Type} [Fintype M] [DecidableEq M] [Fintype A] (μ : M → ℝ)
    (j : A → M) (e : A → ℕ) (m : ℕ) (i₀ : M) :
    ∏ i, μ i ^ ((∑ b, e b • Pi.single (j b) (1 : ℤ) + m • Pi.single i₀ 1 : M → ℤ) i) =
      (∏ b, μ (j b) ^ e b) * μ i₀ ^ m := by
  have key : ∀ i, ((∑ b, e b • Pi.single (j b) (1 : ℤ) + m • Pi.single i₀ 1 : M → ℤ) i) =
      (((∑ b, if i = j b then e b else 0) + (if i = i₀ then m else 0) : ℕ) : ℤ) := by
    intro i; simp [Pi.single_apply, Finset.sum_apply]
  simp_rw [key, zpow_natCast, pow_add, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  simp [pow_ite]

lemma prod_eq_lem {M : Type} [Fintype M] [DecidableEq M] (μ : M → ℝ) (i : M) :
    ∏ x, μ x ^ ((Pi.single i 1 : M → ℤ) x) = μ i := by
  rw [Fintype.prod_eq_single i fun x hx => by simp [hx]]
  simp

lemma aux_eq_lem_13462 (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w) {d N : ℕ} (hd : d ∣ N)
    (hN : w (N : F) = 1) : w (d : F) = 1 := by
  obtain ⟨r, rfl⟩ := hd
  have h1 : w (d : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (r : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h3 : w (d : F) * w (r : F) = 1 := by rw [← map_mul, ← Nat.cast_mul, hN]
  nlinarith [w.nonneg (d : F), w.nonneg (r : F)]

lemma aux_le_lem_7489 {ν a b : ℝ} (hν : 1 ≤ ν) (hab : a ≤ b) : ν ^ a ≤ ν ^ b :=
  Real.rpow_le_rpow_of_exponent_le hν hab

lemma mvpoly_aeval_le_of_coeff_lem_2 {A : Type} (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w)
    {aux_sym_9083 : MvPolynomial A F} {d : ℕ} (hH : aux_sym_9083.IsHomogeneous d) (hc : ∀ β, w (aux_sym_9083.coeff β) ≤ 1)
    {v : A → F} {μ : ℝ} (hμ : 0 ≤ μ) (aux_sym_6589 : ∀ a, w (v a) ≤ μ) : w (MvPolynomial.aeval v aux_sym_9083) ≤ μ ^ d := by
  have he : MvPolynomial.aeval v aux_sym_9083 = MvPolynomial.eval v aux_sym_9083 := rfl
  rw [he, MvPolynomial.eval_eq]
  rcases aux_sym_9083.support.eq_empty_or_nonempty with h0 | aux_sym_8036
  · rw [h0, Finset.sum_empty, map_zero]; positivity
  refine (hna.apply_sum_le_sup aux_sym_8036).trans (Finset.sup'_le _ _ fun β hβ => ?_)
  have aux_sym_8921 : ∑ i ∈ β.support, β i = d := by
    have := hH (MvPolynomial.mem_support_iff.1 hβ)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [map_mul, map_prod]
  calc w (aux_sym_9083.coeff β) * ∏ i ∈ β.support, w (v i ^ β i)
      ≤ 1 * ∏ i ∈ β.support, μ ^ β i := by
        refine mul_le_mul (hc β) ?_ (Finset.prod_nonneg fun i _ => w.nonneg _) zero_le_one
        gcongr with i hi
        rw [map_pow]; exact pow_le_pow_left₀ (w.nonneg _) (aux_sym_6589 i) _
    _ = μ ^ d := by rw [one_mul, Finset.prod_pow_eq_pow_sum, aux_sym_8921]

lemma card_le_of_mvpoly_lem_17 {R A J : Type} [CommRing R] [Fintype J] [DecidableEq J] (u : J → A → R)
    (H : MvPolynomial A R) {d : ℕ} (hH : H.IsHomogeneous d) :
    (aux_sym_6637 u H).support.card ≤ (d + 1) ^ Fintype.card J := by
  classical
  have hh : (aux_sym_6637 u H).IsHomogeneous (1 * d) :=
    hH.aeval _ fun a =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun x _ => MvPolynomial.isHomogeneous_C_mul_X _ _
  rw [one_mul] at hh
  have hle : ∀ β ∈ (aux_sym_6637 u H).support, ∀ j, β j ≤ d := by
    intro β hβ j
    have aux_sym_8921 : ∑ i ∈ β.support, β i = d := by
      have := hh (MvPolynomial.mem_support_iff.1 hβ)
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    by_cases hj : j ∈ β.support
    · rw [← aux_sym_8921]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) hj
    · rw [Finsupp.notMem_support_iff.1 hj]; exact Nat.zero_le _
  let f : (J →₀ ℕ) → J → Fin (d + 1) := fun β j => ⟨min (β j) d, by omega⟩
  have hinj : Set.InjOn f (aux_sym_6637 u H).support := by
    intro β hβ β' hβ' he
    ext j
    have := congr_arg (fun g => (g j : ℕ)) he
    simp only [f] at this
    rwa [min_eq_left (hle β hβ j), min_eq_left (hle β' hβ' j)] at this
  calc (aux_sym_6637 u H).support.card ≤ (Finset.univ : Finset (J → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = (d + 1) ^ Fintype.card J := by simp
namespace IntermediateFieldNumberFieldNs32
variable {F J : Type} [Field F] [Fintype J] (w : AbsoluteValue F ℝ) (ψ : J → ℝ)

def mvpolyCoeffProdDef (p : MvPolynomial J F) : Prop := ∀ β : J →₀ ℕ, w (p.coeff β) ≤ ∏ j, ψ j ^ β j

variable {w ψ}

lemma aux_lem_27315 (hψ : ∀ j, 0 ≤ ψ j) : mvpolyCoeffProdDef w ψ 0 := fun β => by
  have h0 : (0 : MvPolynomial J F).coeff β = 0 := by simp
  rw [h0, map_zero]; exact Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _

lemma mvpoly_lem_46 (hψ : ∀ j, 0 ≤ ψ j) {c : F} (hc : w c ≤ 1) : mvpolyCoeffProdDef w ψ (MvPolynomial.C c) := fun β => by
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h; simpa using hc
  · rw [map_zero]; exact Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _

lemma aux_lem_4824 (hna : IsNonarchimedean w) {p q : MvPolynomial J F} (hp : mvpolyCoeffProdDef w ψ p) (hq : mvpolyCoeffProdDef w ψ q) :
    mvpolyCoeffProdDef w ψ (p + q) := fun β => by
  have hs : (p + q).coeff β = p.coeff β + q.coeff β := by simp
  rw [hs]
  exact (hna _ _).trans (max_le (hp β) (hq β))

lemma aux_lem_9406 (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {p q : MvPolynomial J F} (hp : mvpolyCoeffProdDef w ψ p)
    (hq : mvpolyCoeffProdDef w ψ q) : mvpolyCoeffProdDef w ψ (p * q) := fun β => by
  classical
  rw [MvPolynomial.coeff_mul]
  have aux_sym_8036 : (Finset.HasAntidiagonal.antidiagonal β).Nonempty := ⟨(0, β), by simp⟩
  refine (hna.apply_sum_le_sup aux_sym_8036).trans (Finset.sup'_le _ _ fun x hx => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [map_mul]
  calc w (p.coeff x.1) * w (q.coeff x.2) ≤ (∏ j, ψ j ^ x.1 j) * ∏ j, ψ j ^ x.2 j :=
        mul_le_mul (hp _) (hq _) (w.nonneg _) (Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _)
    _ = ∏ j, ψ j ^ β j := by
        rw [← Finset.prod_mul_distrib, ← hx]
        exact Finset.prod_congr rfl fun j _ => by rw [Finsupp.add_apply, pow_add]

lemma sum_lem_235 (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial J F) (hf : ∀ i ∈ s, mvpolyCoeffProdDef w ψ (f i)) : mvpolyCoeffProdDef w ψ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact aux_lem_27315 hψ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact aux_lem_4824 hna (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma aux_lem_26616 (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {p : MvPolynomial J F} (hp : mvpolyCoeffProdDef w ψ p)
    (n : ℕ) : mvpolyCoeffProdDef w ψ (p ^ n) := by
  induction n with
  | zero => rw [pow_zero, ← MvPolynomial.C_1]; exact mvpoly_lem_46 hψ (by simp)
  | succ n ih => rw [pow_succ]; exact aux_lem_9406 hna hψ ih hp

lemma prod_mem_of_finset_lem_4 (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial J F) (hf : ∀ i ∈ s, mvpolyCoeffProdDef w ψ (f i)) : mvpolyCoeffProdDef w ψ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, ← MvPolynomial.C_1]; exact mvpoly_lem_46 hψ (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact aux_lem_9406 hna hψ (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma mvpoly_lem_153 [DecidableEq J] (hψ : ∀ j, 0 ≤ ψ j) {c : F} (j : J) (hc : w c ≤ ψ j) :
    mvpolyCoeffProdDef w ψ (MvPolynomial.C c * MvPolynomial.X j) := fun β => by
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  split_ifs with h
  · subst h
    rw [mul_one, Fintype.prod_eq_single j fun i hi => by simp [Ne.symm hi]]
    simpa using hc
  · rw [mul_zero, map_zero]; exact Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _

end IntermediateFieldNumberFieldNs32

open IntermediateFieldNumberFieldNs32 in
lemma coeff_prod_le_of_mvpoly_lem_3 {F A J : Type} [Field F] [Fintype J] (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w)
    (H : MvPolynomial A F) (hc : ∀ β, w (H.coeff β) ≤ 1) (u : J → A → F) (ψ : J → ℝ) (hψ : ∀ j, 0 ≤ ψ j)
    (hu : ∀ j a, w (u j a) ≤ ψ j) : ∀ β : J →₀ ℕ, w ((aux_sym_6637 u H).coeff β) ≤ ∏ j, ψ j ^ β j := by
  classical
  have hf : ∀ a, mvpolyCoeffProdDef w ψ (∑ j, MvPolynomial.C (u j a) * MvPolynomial.X j) := fun a =>
    sum_lem_235 hna hψ _ _ fun j _ => mvpoly_lem_153 hψ j (hu j a)
  have key : mvpolyCoeffProdDef w ψ (aux_sym_6637 u H) := by
    unfold aux_sym_6637
    rw [MvPolynomial.as_sum H, map_sum]
    refine sum_lem_235 hna hψ _ _ fun β _ => ?_
    rw [MvPolynomial.aeval_monomial]
    refine aux_lem_9406 hna hψ ?_ (prod_mem_of_finset_lem_4 hna hψ _ _ fun a _ => aux_lem_26616 hna hψ (hf a) _)
    rw [MvPolynomial.algebraMap_eq]
    exact mvpoly_lem_46 hψ (hc β)
  exact key


lemma of_mvpoly_lem_439 {L A : Type} [Field L] (z : AuxStruct13 L F) {H : MvPolynomial A L} {d : ℕ}
    (hH : H.IsHomogeneous d) : (auxDef_13650 z H).IsHomogeneous d := by
  classical
  unfold auxDef_13650
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun β hβ => ?_
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one]
  exact hH (MvPolynomial.mem_support_iff.1 hβ)

lemma sum_eq_lem_116 {M : Type} [DecidableEq M] (β : M →₀ ℕ) :
    (β.sum fun i k => k • (Pi.single i (1 : ℤ) : M → ℤ)) = fun i => (β i : ℤ) := by
  funext i
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq]
  split_ifs with h
  · simp
  · simp [Finsupp.notMem_support_iff.1 h]

lemma coeff_sum_iff_of_number_field_lem (hPG : prodDef_57) (h_step_51813 : numberFieldFinsetCardDef_9) (aux_sym_5794 : AuxNs1781)
    (hPow : mvpolyCardCoeffDef_6) (h_step_39906 : matrixDetFinsetDef_3) (aux_sym_1388 : mvpolyCardCoeffDef_3) (h_step_43054 : AuxNs5988) (G : ℕ → ℕ)
    (hG : Monotone G) {K : Type} [NumberField F] [Field K] [Algebra F K] (𝓑 : AuxNs143 F K)
    (q : 𝓑.AuxNs73 → aux_decl_252 F K) (aux_sym_4373 : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (aux_sym_5690 : AuxStruct13 aux_sym_4373.L F) (Γ : Finset K)
    (g k' D₀ D₁ : ℕ)
    (hΓ : ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (x : M → aux_decl_252 F K) (k D L : ℕ)
        (S : AuxStruct2 F M L), Fintype.card M ≤ g → (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → G (g + k) ≤ D →
          4 * D ≤ L → DerivFinsetCardStruct 𝓑 q x Γ S → ∀ e ≤ Fintype.card 𝓑.AuxNs73, ∀ β : M →₀ ℕ,
            (aux_sym_6637 (fun i a => aux_sym_42 (x i) (𝓑.s a)) (auxDef_13650 aux_sym_5690 (mvpolyDef_171 aux_sym_4373 e D))).coeff β ∈
              S.V (fun i => β i) (D ^ 2 / (k + 1)) (G (g + D)))
    (h_step_19176 : G (g + k') ≤ D₀) (h_step_36239 : 1 ≤ D₀)
    (M' : Type) [Fintype M'] [DecidableEq M'] [Nonempty M'] (x' : M' → aux_decl_252 F K)
    (hM' : Fintype.card M' ≤ g) (hst : ∀ i, ∀ f ∈ (x' i).1, 𝓑.D f ∈ (x' i).1) (w : AbsoluteValue F ℝ)
    (μ : M' → ℝ) (ν θ : ℝ) (hμ : ∀ i, 0 < μ i) (hν : 1 ≤ ν) (hθ : 1 ≤ θ)
    (h_step_14488 : IsNonarchimedean w ∨ 2 ≤ θ) (h_step_37815 : ∀ j : ℕ, j ≤ 4 * D₁ → w (j : F)⁻¹ ≤ θ)
    (h_step_13255 : ∀ i, ∀ f ∈ Γ, f ∈ (x' i).1 ∧ w (aux_sym_42 (x' i) f) ≤ ν ∧ ∀ m < 4 * D₁, 𝓑.D^[m] f ≠ 0 →
      aux_sym_42 (x' i) (𝓑.D^[m] f) ≠ 0 ∧
        w (aux_sym_42 (x' i) (𝓑.D^[m + 1] f) / aux_sym_42 (x' i) (𝓑.D^[m] f)) ≤ μ i)
    (hdiff : ∀ i (c : F), (∃ l ≠ i, c = aux_sym_42 (x' l) 𝓑.t) ∨ (∃ j, c = aux_sym_42 (q j) 𝓑.t) ∨
      (∃ e ≤ Fintype.card 𝓑.AuxNs73, c = (e : ℕ)) → aux_sym_42 (x' i) 𝓑.t ≠ c ∧ w (aux_sym_42 (x' i) 𝓑.t - c)⁻¹ ≤ μ i) :
    ∃ S : AuxStruct2 F M' (4 * D₁), (∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ) ∧
      ∀ H ∈ mvpolyFinsetCardDef_12 aux_sym_4373 aux_sym_5690 D₀ D₁, ∀ β : M' →₀ ℕ,
        (aux_sym_6637 (fun i a => aux_sym_42 (x' i) (𝓑.s a)) H).coeff β ∈ S.V (β.sum fun i k => k • Pi.single i 1)
          ((D₁.factorial ^ 2 : ℕ) / (k' + 1)) (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) := by
  classical
  obtain ⟨S, hS⟩ := hPG F M' (4 * D₁) w μ ν θ hμ hν hθ h_step_14488 h_step_37815
  have hT : DerivFinsetCardStruct 𝓑 q x' Γ S :=
    h_step_51813 aux_sym_5794 F K 𝓑 q M' x' Γ (4 * D₁) S w μ ν θ hμ hν hθ hS hst h_step_13255 hdiff
  refine ⟨S, hS, fun H hH β => ?_⟩
  obtain ⟨⟨e, D⟩, hp, rfl⟩ := Finset.mem_image.1 hH
  obtain ⟨he, hD⟩ := Finset.mem_product.1 hp
  have aux_sym_7719 : e ≤ Fintype.card 𝓑.AuxNs73 := Nat.lt_succ_iff.1 (Finset.mem_range.1 he)
  obtain ⟨hD0, hD1⟩ := Finset.mem_Icc.1 hD
  have h_step_19598 : 1 ≤ D := h_step_36239.trans hD0
  have h_step_40869 : (auxDef_13650 aux_sym_5690 (mvpolyDef_171 aux_sym_4373 e D)).IsHomogeneous (D ^ 2) :=
    of_mvpoly_lem_439 aux_sym_5690 ((h_step_43054 F K 𝓑 Empty aux_sym_4373).2 e D).1
  have hc := hΓ M' x' k' D (4 * D₁) S hM' hst (h_step_19176.trans hD0) (by omega) hT e aux_sym_7719
  have hsupp : (aux_sym_6637 (fun i a => aux_sym_42 (x' i) (𝓑.s a)) (auxDef_13650 aux_sym_5690 (mvpolyDef_171 aux_sym_4373 e D))).support.card ≤
      2 ^ ((D ^ 2 + 1) * Fintype.card M') := by
    calc _ ≤ (D ^ 2 + 1) ^ Fintype.card M' := card_le_of_mvpoly_lem_17 _ _ h_step_40869
      _ ≤ (2 ^ (D ^ 2 + 1)) ^ Fintype.card M' := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = _ := by rw [← pow_mul]
  have hmem := hPow h_step_39906 aux_sym_1388 F M' M' 𝓑.AuxNs73 (4 * D₁) S (fun i => Pi.single i 1)
    (fun i a => aux_sym_42 (x' i) (𝓑.s a)) (auxDef_13650 aux_sym_5690 (mvpolyDef_171 aux_sym_4373 e D)) ((D : ℝ) ^ 2 / (k' + 1)) (G (g + D))
    ((D ^ 2 + 1) * Fintype.card M') (D₁.factorial ^ 2 / D ^ 2) hsupp
    (fun β => by simpa only [sum_eq_lem_116] using hc β) β
  have hdvd : D ^ 2 ∣ D₁.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial h_step_19598 hD1) 2
  refine S.mono _ _ _ _ _ (le_of_eq ?_) ?_ hmem
  · have e1 : ((D₁.factorial ^ 2 / D ^ 2 : ℕ) : ℝ) * (D : ℝ) ^ 2 = ((D₁.factorial ^ 2 : ℕ) : ℝ) := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    rw [← e1]; ring
  · refine Nat.mul_le_mul (Nat.div_le_self _ _) (add_le_add (hG (by omega)) (Nat.mul_le_mul ?_ hM'))
    exact Nat.add_le_add_right (Nat.pow_le_pow_left hD1 2) 1

lemma sum_lem_120 {M B : Type} [DecidableEq M] (β : M ⊕ B →₀ ℕ) (i : M) :
    (β.sum fun j k => k • (Sum.elim (fun i => (Pi.single i (1 : ℤ) : M → ℤ)) (fun _ => 0) j)) i =
      (β (Sum.inl i) : ℤ) := by
  classical
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single (Sum.inl i)]
  · simp
  · rintro (i' | b) _ aux_sym_8036
    · have : i ≠ i' := fun h => aux_sym_8036 (by rw [h])
      simp [Pi.single_apply, this]
    · simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

lemma card_coeff_ne_zero_of_number_field_lem (hPG : prodDef_57) (h_step_10607 : auxDef_2816) (h_step_51813 : numberFieldFinsetCardDef_9)
    (aux_sym_5794 : AuxNs1781) (hPow : mvpolyCardCoeffDef_6) (h_step_39906 : matrixDetFinsetDef_3) (aux_sym_1388 : mvpolyCardCoeffDef_3) (h_step_43054 : AuxNs5988)
    (h_step_13557 : numberFieldMatrixDetDef_15) (G : ℕ → ℕ) (hG : Monotone G) (h_step_36959 : mvpolyFinsetCardDef_5 G)
    {K : Type} [NumberField F] [Field K] [Algebra F K] (𝓑 : AuxNs143 F K) (y : K) (H : ℝ)
    (q : 𝓑.AuxNs73 → aux_decl_252 F K) (aux_sym_4373 : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (aux_sym_5690 : AuxStruct13 aux_sym_4373.L F) (Γ : Finset K)
    (g k k' D₀ D₁ g'' aux_sym_9989 : ℕ)
    (hΓ : ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (x : M → aux_decl_252 F K) (k D L : ℕ)
        (S : AuxStruct2 F M L), Fintype.card M ≤ g → (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → G (g + k) ≤ D →
          4 * D ≤ L → DerivFinsetCardStruct 𝓑 q x Γ S → ∀ e ≤ Fintype.card 𝓑.AuxNs73, ∀ β : M →₀ ℕ,
            (aux_sym_6637 (fun i a => aux_sym_42 (x i) (𝓑.s a)) (auxDef_13650 aux_sym_5690 (mvpolyDef_171 aux_sym_4373 e D))).coeff β ∈
              S.V (fun i => β i) (D ^ 2 / (k + 1)) (G (g + D)))
    (h_step_19176 : G (g + k') ≤ D₀) (h_step_36239 : 1 ≤ D₀) (hk' : (k' : ℝ) + 1 = 2 ^ Fintype.card 𝓑.AuxNs73 * ((k : ℝ) + 1))
    (h_step_21670 : AuxNs3886 ⊥ (D₁.factorial ^ 2) (mvpolyFinsetCardDef_12 aux_sym_4373 aux_sym_5690 D₀ D₁))
    (hg1 : D₁.factorial ^ 2 + (mvpolyFinsetCardDef_12 aux_sym_4373 aux_sym_5690 D₀ D₁).card + Fintype.card 𝓑.AuxNs73 ≤ g'')
    (hg2 : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ g'') (h_step_8977 : G g'' ≤ aux_sym_9989)
    (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M)
    (hM : Fintype.card M ≤ g) (hMg : Fintype.card M + Fintype.card 𝓑.AuxNs73 ≤ g'')
    (x : M → aux_decl_252 F K) (z : AuxStruct13 P.L F) (hx : ∀ i, AuxNs5089 𝓑 y H (x i)) (hz : DerivationAlgHomStruct2 P z (Sum.elim q x))
    (hsx : ∀ i a, 𝓑.s a ∈ (x i).1) (aux_sym_6395 : (Matrix.of fun b c => aux_sym_42 (x (j c)) (𝓑.s b)).det ≠ 0) :
    ∃ (c : 𝓑.AuxNs73 → F) (m : 𝓑.AuxNs73 → ℕ) (e : 𝓑.AuxNs73 → 𝓑.AuxNs73 → ℕ),
      (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.AuxNs73 * m a) ∧
      ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ), (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → (∀ i, 0 < μ i) →
        (∀ ν : ℝ, 1 ≤ ν →
          (∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (aux_sym_42 (x i) f) ≤ ν ∧ ∀ m < 4 * D₁, 𝓑.D^[m] f ≠ 0 →
            aux_sym_42 (x i) (𝓑.D^[m] f) ≠ 0 ∧
              w (aux_sym_42 (x i) (𝓑.D^[m + 1] f) / aux_sym_42 (x i) (𝓑.D^[m] f)) ≤ μ i) →
          (∀ i (c : F), (∃ l ≠ i, c = aux_sym_42 (x l) 𝓑.t) ∨ (∃ j, c = aux_sym_42 (q j) 𝓑.t) ∨
            (∃ e ≤ Fintype.card 𝓑.AuxNs73, c = (e : ℕ)) →
              aux_sym_42 (x i) 𝓑.t ≠ c ∧ w (aux_sym_42 (x i) 𝓑.t - c)⁻¹ ≤ μ i) →
          ∀ a i, w (c a * z.val (aux_sym_5765 P j a i) ^ m a) ≤
            max 1 (w ((2 ^ aux_sym_9989 * (4 * D₁).factorial ^ aux_sym_9989 : ℕ) : F)) *
              max 1 (w ((2 ^ aux_sym_9989 * (4 * D₁).factorial ^ aux_sym_9989 : ℕ) : F)⁻¹) *
              ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1)))) ∧
        (IsNonarchimedean w →
          (∀ e' ≤ Fintype.card 𝓑.AuxNs73, ∀ D β, D ≤ D₁ → w ((auxDef_13650 aux_sym_5690 (mvpolyDef_171 aux_sym_4373 e' D)).coeff β) ≤ 1) →
          (∀ i a, w (z.val (aux_sym_317 P (.inr i) a)) ≤ μ i) →
          ∀ a b, w (c a * z.val (matrixDef_7 P j a b) ^ m a) ≤ ∏ b', μ (j b') ^ e a b') := by
  classical
  obtain ⟨v, aux_sym_6589, hvc, h_step_51869⟩ := h_step_13557 aux_sym_5794 F K 𝓑 y H q M P j x z hx hz aux_sym_6395
  have hn : 0 < D₁.factorial ^ 2 := by positivity
  choose c m e hc hm he hE using fun a =>
    h_step_36959 F 𝓑.AuxNs73 (D₁.factorial ^ 2) g'' (mvpolyFinsetCardDef_12 aux_sym_4373 aux_sym_5690 D₀ D₁) v a hn h_step_21670 hg1
  refine ⟨c, m, e, fun a => ⟨hc a, hm a, he a⟩, fun w μ hw hμ => ⟨fun ν hν h_step_13255 hdiff a i => ?_,
    fun hna hint aux_sym_7047 a b => ?_⟩⟩
  · obtain ⟨θ, h_step_37396, h_step_14488, h_step_37815, h_step_32036⟩ := h_step_10607 F w (4 * D₁) aux_sym_9989 hw
    obtain ⟨S, hS, hSc⟩ := coeff_sum_iff_of_number_field_lem hPG h_step_51813 aux_sym_5794 hPow h_step_39906 aux_sym_1388 h_step_43054 G hG 𝓑 q aux_sym_4373 aux_sym_5690 Γ g k' D₀ D₁ hΓ
      h_step_19176 h_step_36239 M x hM (fun i => (hx i).1) w μ ν θ hμ hν h_step_37396 h_step_14488 h_step_37815 h_step_13255 hdiff
    have h_step_7159 : ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1) =
        1 / ((k' : ℝ) + 1) * ((D₁.factorial ^ 2 : ℕ) : ℝ) := by ring
    have h := hE a M M (4 * D₁) S (fun i => Pi.single i 1) (fun i a => aux_sym_42 (x i) (𝓑.s a)) j
      (1 / ((k' : ℝ) + 1)) (by positivity) (by omega) (fun b => (aux_sym_6589 b).symm)
      (fun aux_sym_9083 h_step_13707 β => S.mono _ _ _ _ _ (le_of_eq h_step_7159) hg2 (hSc aux_sym_9083 h_step_13707 β)) i
    rw [hS, sum_prod_lem_29] at h
    have hν' : (2 : ℝ) ^ Fintype.card 𝓑.AuxNs73 * (1 / ((k' : ℝ) + 1)) * (m a : ℝ) =
        (m a : ℝ) / (k + 1) := by
      rw [hk']; field_simp
    rw [hν'] at h
    rw [(h_step_51869 a i).2]
    have h_step_23956 : θ ^ G g'' ≤ max 1 (w ((2 ^ aux_sym_9989 * (4 * D₁).factorial ^ aux_sym_9989 : ℕ) : F)) *
        max 1 (w ((2 ^ aux_sym_9989 * (4 * D₁).factorial ^ aux_sym_9989 : ℕ) : F)⁻¹) :=
      (pow_le_pow_right₀ h_step_37396 h_step_8977).trans h_step_32036
    have hX : 0 ≤ (∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1)) := by
      exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun b _ => pow_nonneg (hμ _).le _)
        (pow_nonneg (hμ i).le _)) (Real.rpow_nonneg (by linarith) _)
    refine h.trans ?_
    rw [mul_assoc (θ ^ G g'')]
    exact mul_le_mul_of_nonneg_right h_step_23956 hX
  · obtain ⟨S₀, h_step_11691⟩ := hPG F M 0 w μ 1 1 hμ le_rfl le_rfl (Or.inl hna) (fun j hj => by
      rw [Nat.le_zero.1 hj]; simp)
    let wt : M ⊕ 𝓑.AuxNs73 → M → ℤ := Sum.elim (fun i => Pi.single i 1) (fun _ => 0)
    let u : M ⊕ 𝓑.AuxNs73 → 𝓑.AuxNs73 → F := Sum.elim (fun i a => aux_sym_42 (x i) (𝓑.s a)) (fun b => Pi.single b 1)
    have h_step_1074 : ∀ i a, w (aux_sym_42 (x i) (𝓑.s a)) ≤ μ i := fun i a => by
      have h2 : z.val (aux_sym_317 P (.inr i) a) = aux_sym_42 (x i) (𝓑.s a) := (hz.mem (.inr i) _ (hsx i a)).2
      rw [← h2]; exact aux_sym_7047 i a
    have h_step_18469 : ∀ aux_sym_9083 ∈ mvpolyFinsetCardDef_12 aux_sym_4373 aux_sym_5690 D₀ D₁, ∀ β, w (aux_sym_9083.coeff β) ≤ 1 := by
      intro aux_sym_9083 h_step_13707 β
      obtain ⟨⟨e', D⟩, hp, rfl⟩ := Finset.mem_image.1 h_step_13707
      obtain ⟨aux_sym_7719, hD⟩ := Finset.mem_product.1 hp
      have hb : IntermediateFieldNumberFieldNs32.mvpolyCoeffProdDef w (fun _ : 𝓑.AuxNs73 => (1 : ℝ)) (auxDef_13650 aux_sym_5690 (mvpolyDef_171 aux_sym_4373 e' D)) := fun β => by
        simpa using hint e' (Nat.lt_succ_iff.1 (Finset.mem_range.1 aux_sym_7719)) D β (Finset.mem_Icc.1 hD).2
      simpa using IntermediateFieldNumberFieldNs32.aux_lem_26616 hna (fun _ => zero_le_one) hb _ β
    have hψ : ∀ j : M ⊕ 𝓑.AuxNs73, 0 ≤ Sum.elim μ (fun _ => (1 : ℝ)) j := by
      rintro (i | b)
      · exact (hμ i).le
      · exact zero_le_one
    have hu : ∀ j a, w (u j a) ≤ Sum.elim μ (fun _ => (1 : ℝ)) j := by
      rintro (i | b) a'
      · exact h_step_1074 i a'
      · simp only [u, Sum.elim_inr, Pi.single_apply]
        split_ifs <;> simp
    have h := hE a M (M ⊕ 𝓑.AuxNs73) 0 S₀ wt u (Sum.inl ∘ j) 0 le_rfl
      (by rw [Fintype.card_sum]; exact hMg) (fun b => by simp [u, aux_sym_6589 b])
      (fun aux_sym_9083 h_step_13707 β => by
        rw [h_step_11691]
        have hb := coeff_prod_le_of_mvpoly_lem_3 w hna aux_sym_9083 (h_step_18469 aux_sym_9083 h_step_13707) u _ hψ hu β
        rw [Fintype.prod_sum_type] at hb
        simp only [Sum.elim_inl, Sum.elim_inr, one_pow, Finset.prod_const_one, mul_one] at hb
        simp only [one_pow, one_mul, Real.one_rpow, mul_one]
        refine hb.trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
        rw [sum_lem_120, zpow_natCast])
      (Sum.inr b)
    rw [h_step_11691] at h
    have hw : (∑ b', e a b' • wt ((Sum.inl ∘ j) b') + m a • wt (Sum.inr b)) =
        ∑ b', e a b' • Pi.single (j b') (1 : ℤ) + 0 • Pi.single (j b) (1 : ℤ) := by
      simp [wt]
    have aux_sym_1520 : u (Sum.inr b) = Pi.single b 1 := rfl
    rw [hw, sum_prod_lem_29, aux_sym_1520] at h
    rw [(hvc a b).2]
    simpa using h

end AuxNs4159
end AuxNs3019.AuxNs6255
