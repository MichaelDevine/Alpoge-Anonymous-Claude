module
public import Proofs.Submodule.SubmoduleIdealLocalRingIff2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6114.AuxNs511
open MvPowerSeries IsLocalRing Finsupp SubmoduleIdealNs

theorem complex_lem_12 (Λ : PeriodPair) : (Λ.lattice : Set ℂ).Countable :=
  (Set.countable_range fun p : ℤ × ℤ => (p.1 : ℂ) * Λ.ω₁ + p.2 * Λ.ω₂).mono fun y hy => by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hy
    exact ⟨(m, n), rfl⟩

theorem aux_lem_1838 (Λ : PeriodPair) (s : Finset ℂ) : ∃ b, ∀ q ∈ s, b - q ∉ Λ.lattice := by
  by_contra h
  push Not at h
  have hc : (⋃ q ∈ (s : Set ℂ), (fun l => q + l) '' (Λ.lattice : Set ℂ)).Countable :=
    s.finite_toSet.countable.biUnion fun q _ => (complex_lem_12 Λ).image _
  refine not_countable_complex (hc.mono fun b _ => ?_)
  obtain ⟨q, hq, hb⟩ := h b
  exact Set.mem_biUnion (Finset.mem_coe.2 hq) ⟨b - q, hb, add_sub_cancel q b⟩

theorem of_complex_lem_779 {Λ : PeriodPair} {a b : ℂ} (h : a - b ∉ Λ.lattice) : b - a ∉ Λ.lattice :=
  fun h' => h (by simpa using Λ.lattice.neg_mem h')

theorem aux_lem_29737 (Λ : PeriodPair) (c : ℂ) (D : Finset ℂ) : ∃ b b' : ℂ, ∀ q ∈ D,
    q - b ∉ Λ.lattice ∧ q - b' ∉ Λ.lattice ∧ q - -(c + b + b') ∉ Λ.lattice := by
  classical
  obtain ⟨b, hb⟩ := aux_lem_1838 Λ D
  obtain ⟨b', hb'⟩ := aux_lem_1838 Λ (D ∪ D.image fun q => -(q + c + b))
  refine ⟨b, b', fun q hq => ⟨of_complex_lem_779 (hb q hq), of_complex_lem_779 (hb' q (Finset.mem_union_left _ hq)), ?_⟩⟩
  have := hb' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
  rwa [show b' - -(q + c + b) = q - -(c + b + b') by ring] at this

def complexProdDef_8 (θ : ℂ → ℂ) {n : ℕ} (a : Fin n → ℂ) (t : ℂ) : ℂ := ∏ j, θ (t - a j)

variable {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ}

theorem iff_of_complex_lem_41 (hθ : AuxNs431 Λ η θ) {n : ℕ} (a : Fin n → ℂ) (t : ℂ) :
    complexProdDef_8 θ a t ≠ 0 ↔ ∀ j, t - a j ∉ Λ.lattice := by
  simp [complexProdDef_8, Finset.prod_ne_zero_iff, hθ.zero_iff]

theorem complex_deriv_lem_147 (hθ : AuxNs431 Λ η θ) {n : ℕ} (a : Fin n → ℂ) : Differentiable ℂ (complexProdDef_8 θ a) := by
  have : complexProdDef_8 θ a = ∏ j, fun t => θ (t - a j) := by ext; simp [complexProdDef_8, Finset.prod_apply]
  rw [this]
  exact Differentiable.finsetProd fun j _ => hθ.differentiable.comp (differentiable_id.sub_const _)

theorem of_complex_sum_lem (hθ : AuxNs431 Λ η θ) {n N : ℕ} (hn : n = 2 * N) (a : Fin n → ℂ) (ha : ∑ j, a j = 0) :
    AuxNs6166 Λ η N (complexProdDef_8 θ a) := by
  refine ⟨complex_deriv_lem_147 hθ a, fun ω hω z => ?_⟩
  obtain ⟨s, hs⟩ := hθ.period ω hω
  have e : ∀ j, θ (z + ω - a j) = (s : ℤ) * Complex.exp (η ω * (z - a j + ω / 2)) * θ (z - a j) := fun j => by
    rw [show z + ω - a j = z - a j + ω by ring, hs]
  have aux_sym_4074 : ((s : ℤ) : ℂ) ^ n = 1 := by
    rw [hn, pow_mul, ← Int.cast_pow, sq, ← Units.val_mul, Int.units_mul_self]; simp
  have hsum : ∑ j, η ω * (z - a j + ω / 2) = N * η ω * (2 * z + ω) := by
    rw [Finset.sum_congr rfl fun j _ => (by ring : η ω * (z - a j + ω / 2) = η ω * (z + ω / 2) - η ω * a j),
      Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, ha, Finset.card_univ, Fintype.card_fin, hn]
    ring
  simp only [complexProdDef_8, e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_sum, aux_sym_4074, one_mul, hsum]

theorem aux_lem_18353 : AuxNs6166 Λ η 0 fun _ => 1 := ⟨differentiable_const _, fun _ _ _ => by simp⟩

theorem aux_lem_49 {N : ℕ} {u v : ℂ → ℂ} (hu : AuxNs6166 Λ η N u) (aux_sym_6589 : AuxNs6166 Λ η N v) (i : Fin 2) :
    (fun z : Fin 2 → ℂ => u (z i) * v (z i.rev)) ∈ aux_decl_58 Λ η N := by
  fin_cases i
  · exact Submodule.subset_span ⟨u, v, hu, aux_sym_6589, rfl⟩
  · exact Submodule.subset_span ⟨v, u, aux_sym_6589, hu, funext fun z => mul_comm _ _⟩

theorem complex_mem_of_deriv_lem_2 {u : ℂ → ℂ} (hu : Differentiable ℂ u) (i : Fin 2) : (fun z : Fin 2 → ℂ => u (z i)) ∈ aux_sym_1562 :=
  fun z _ => AnalyticAt.comp (g := u) (f := fun z : Fin 2 → ℂ => z i) (hu.analyticAt (z i))
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt z)

theorem deriv_eq_of_complex_lem_29 {u : ℂ → ℂ} (hu : Differentiable ℂ u) (i j : Fin 2) (z : Fin 2 → ℂ) :
    auxDef_10045 j (fun z => u (z i)) z = if i = j then deriv u (z i) else 0 := by
  have h : HasFDerivAt (fun z : Fin 2 → ℂ => u (z i)) (deriv u (z i) • ContinuousLinearMap.proj i) z :=
    HasDerivAt.comp_hasFDerivAt (h₂ := u) (f := fun z : Fin 2 → ℂ => z i) z (hu (z i)).hasDerivAt
      (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 2 => ℂ) i z)
  rw [auxDef_10045, h.fderiv]
  simp [Pi.single_apply]

theorem eq_of_complex_lem_436 (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) : constantCoeff (aux_sym_3864 x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change aux_sym_3864 x f 0 = f x
  simp [aux_sym_3864]

theorem coeff_eq_of_complex_lem_8 (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) (j : Fin 2) :
    coeff (single j 1) (aux_sym_3864 x f) = auxDef_10045 j f x := by
  change aux_sym_3864 x f (single j 1) = _
  fin_cases j <;> simp [aux_sym_3864]

theorem aux_lem_29262 (aux_sym_6436 : AuxNs6366) (x : Fin 2 → ℂ) {f g : (Fin 2 → ℂ) → ℂ} (hf : f ∈ aux_sym_1562) (hg : g ∈ aux_sym_1562) :
    aux_sym_3864 x (f * g) = aux_sym_3864 x f * aux_sym_3864 x g := by
  obtain ⟨ι, -, h⟩ := (aux_sym_6436 x).1
  simpa [h] using map_mul ι ⟨f, hf⟩ ⟨g, hg⟩

theorem aux_sym_782 (aux_sym_6436 : AuxNs6366) (x : Fin 2 → ℂ) {f g : (Fin 2 → ℂ) → ℂ} (hf : f ∈ aux_sym_1562) (hg : g ∈ aux_sym_1562) :
    aux_sym_3864 x (f + g) = aux_sym_3864 x f + aux_sym_3864 x g := by
  obtain ⟨ι, -, h⟩ := (aux_sym_6436 x).1
  simpa [h] using map_add ι ⟨f, hf⟩ ⟨g, hg⟩

theorem eq_of_complex_lem_549 (aux_sym_6436 : AuxNs6366) (x : Fin 2 → ℂ) (c : ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ aux_sym_1562) :
    aux_sym_3864 x (c • f) = c • aux_sym_3864 x f := by
  obtain ⟨ι, -, h⟩ := (aux_sym_6436 x).1
  simpa [h] using map_smul ι c ⟨f, hf⟩

theorem eq_zero_of_complex_lem_150 (aux_sym_6436 : AuxNs6366) (x : Fin 2 → ℂ) : aux_sym_3864 x 0 = 0 := by
  obtain ⟨ι, -, h⟩ := (aux_sym_6436 x).1
  simpa [h] using map_zero ι

theorem eq_of_complex_lem_967 (aux_sym_6436 : AuxNs6366) (x : Fin 2 → ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ aux_sym_1562) (n : ℕ) :
    aux_sym_3864 x (f ^ n) = aux_sym_3864 x f ^ n := by
  obtain ⟨ι, -, h⟩ := (aux_sym_6436 x).1
  simpa [h] using map_pow ι ⟨f, hf⟩ n

theorem complex_mem_of_coeff_lem (ol : AuxNs6555) {F : AuxNs4335 ℂ} {i : Fin 2} {d : ℂ} (h₀ : constantCoeff F = 0)
    (h₁ : ∀ j, coeff (single j 1) F = if i = j then d else 0) : F - d • X i ∈ maximalIdeal (AuxNs4335 ℂ) ^ 2 := by
  classical
  rw [complex_iff_lem_34 ol]
  refine nat_le_order fun μ hμ => ?_
  rw [aux_eq_lem_6499] at hμ
  simp only [map_sub, map_smul, coeff_X, smul_eq_mul]
  obtain h | h | h : (μ 0 = 0 ∧ μ 1 = 0) ∨ (μ 0 = 1 ∧ μ 1 = 0) ∨ (μ 0 = 0 ∧ μ 1 = 1) := by omega
  · obtain rfl : μ = 0 := Finsupp.ext (Fin.forall_fin_two.2 ⟨h.1, h.2⟩)
    simp [coeff_zero_eq_constantCoeff_apply, h₀, eq_comm (a := (0 : Fin 2 →₀ ℕ))]
  · obtain rfl : μ = single 0 1 := Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [h.1], by simp [h.2]⟩)
    rw [h₁]
    fin_cases i <;> simp [Finsupp.single_left_inj one_ne_zero]
  · obtain rfl : μ = single 1 1 := Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [h.1], by simp [h.2]⟩)
    rw [h₁]
    fin_cases i <;> simp [Finsupp.single_left_inj one_ne_zero]

theorem complex_mem_lem_54 {F U : AuxNs4335 ℂ} {i : Fin 2} {d : ℂ} (h : F - d • X i ∈ maximalIdeal (AuxNs4335 ℂ) ^ 2) : F * U - (d * constantCoeff U) • X i ∈ maximalIdeal (AuxNs4335 ℂ) ^ 2 := by
  have hU : U - C (constantCoeff U) ∈ maximalIdeal (AuxNs4335 ℂ) := aux_iff_lem_5.2 (by simp)
  have hX : d • (X i : AuxNs4335 ℂ) ∈ maximalIdeal (AuxNs4335 ℂ) :=
    Submodule.smul_of_tower_mem _ _ (aux_iff_lem_5.2 (constantCoeff_X i))
  rw [show F * U - (d * constantCoeff U) • X i = (F - d • X i) * U + d • X i * (U - C (constantCoeff U)) by
    simp only [smul_eq_C_mul, map_mul]; ring]
  refine add_mem (Ideal.mul_mem_right _ _ h) ?_
  rw [sq]
  exact Ideal.mul_mem_mul hX hU

theorem deriv_ne_zero_of_linear_map_complex_lem {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ} (hθ : AuxNs431 Λ η θ) {n : ℕ}
    (a : Fin (n + 1) → ℂ) (h : ∀ j : Fin n, a 0 - a j.succ ∉ Λ.lattice) : deriv (complexProdDef_8 θ a) (a 0) ≠ 0 := by
  have e : complexProdDef_8 θ a = (fun t => θ (t - a 0)) * complexProdDef_8 θ (Fin.tail a) := by
    ext t; simp [complexProdDef_8, Fin.prod_univ_succ, Fin.tail]
  have h₁ : HasDerivAt (fun t => θ (t - a 0)) (deriv θ (a 0 - a 0)) (a 0) :=
    ((hθ.differentiable _).hasDerivAt).comp_sub_const _ _
  have h₂ := h₁.mul (complex_deriv_lem_147 hθ (Fin.tail a) (a 0)).hasDerivAt
  rw [e, h₂.deriv, sub_self, (hθ.zero_iff 0).2 (zero_mem _), zero_mul, add_zero]
  exact mul_ne_zero (hθ.simple 0 (zero_mem _)) ((iff_of_complex_lem_41 hθ _ _).2 h)


def submoduleLinearMapComplexDef_4 {Γ : Type} (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (x : Γ → Fin 2 → ℂ) (W : Γ → AuxNs4335 ℂ) (aux_sym_6436 : AuxNs6366)
    (he : ∀ n, ∀ h ∈ aux_decl_58 Λ η n, h ∈ aux_sym_1562) (n : ℕ) : Submodule ℂ (Γ → AuxNs4335 ℂ) where
  carrier := {v | ∃ h ∈ aux_decl_58 Λ η n, v = fun γ => aux_sym_3864 (x γ) h * W γ ^ n}
  add_mem' := by
    rintro _ _ ⟨h₁, m₁, rfl⟩ ⟨h₂, m₂, rfl⟩
    exact ⟨h₁ + h₂, add_mem m₁ m₂, funext fun γ => by
      simp only [Pi.add_apply]; rw [aux_sym_782 aux_sym_6436 _ (he n _ m₁) (he n _ m₂)]; ring⟩
  zero_mem' := ⟨0, zero_mem _, funext fun γ => by simp [eq_zero_of_complex_lem_150 aux_sym_6436]⟩
  smul_mem' := by
    rintro c _ ⟨h, m, rfl⟩
    exact ⟨c • h, Submodule.smul_mem _ c m, funext fun γ => by
      simp only [Pi.smul_apply]; rw [eq_of_complex_lem_549 aux_sym_6436 _ c (he n _ m), smul_mul_assoc]⟩

end AuxNs511

open AuxNs511 SubmoduleIdealNs MvPowerSeries IsLocalRing Finsupp in
theorem aux_lem_13043 : AuxNs511 := by
  intro ol aux_sym_6436 sl Λ η θ hθ Γ _ x hx
  classical
  have he : ∀ n, ∀ h ∈ aux_decl_58 Λ η n, h ∈ aux_sym_1562 := fun n h hh => ((sl Λ η θ hθ n).1 h hh).1
  have hmul : ∀ a b, ∀ f ∈ aux_decl_58 Λ η a, ∀ g ∈ aux_decl_58 Λ η b, f * g ∈ aux_decl_58 Λ η (a + b) :=
    fun a b f hf g hg => (sl Λ η θ hθ a).2.1 b (Submodule.mul_mem_mul hf hg)
  obtain ⟨b₀, hb₀⟩ := aux_lem_1838 Λ (Finset.univ.image (fun p : Γ × Fin 2 => x p.1 p.2) ∪
    Finset.univ.image fun p : Γ × Fin 2 => -x p.1 p.2)
  have hpos : ∀ γ i, x γ i - b₀ ∉ Λ.lattice := fun γ i => of_complex_lem_779
    (hb₀ _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(γ, i), Finset.mem_univ _, rfl⟩)))
  have hneg : ∀ γ i, x γ i - -b₀ ∉ Λ.lattice := fun γ i => by
    have := hb₀ _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(γ, i), Finset.mem_univ _, rfl⟩))
    rwa [show b₀ - -x γ i = x γ i - -b₀ by ring] at this
  set φ := complexProdDef_8 θ ![b₀, -b₀]
  set χ := complexProdDef_8 θ ![b₀, -b₀, b₀, -b₀]
  have hφ : AuxNs6166 Λ η 1 φ := of_complex_sum_lem hθ rfl _ (by simp)
  have hχ : AuxNs6166 Λ η 2 χ := of_complex_sum_lem hθ rfl _ (by simp [Fin.sum_univ_four])
  have h_step_1004 : ∀ γ i, φ (x γ i) ≠ 0 := fun γ i => (iff_of_complex_lem_41 hθ _ _).2 fun j => by
    fin_cases j
    · exact hpos γ i
    · exact hneg γ i
  have h_step_30991 : ∀ γ i, χ (x γ i) ≠ 0 := fun γ i => (iff_of_complex_lem_41 hθ _ _).2 fun j => by
    fin_cases j
    · exact hpos γ i
    · exact hneg γ i
    · exact hpos γ i
    · exact hneg γ i
  set w : (Fin 2 → ℂ) → ℂ := fun z => φ (z 0) * φ (z 1)
  have hw : w ∈ aux_decl_58 Λ η 1 := Submodule.subset_span ⟨φ, φ, hφ, hφ, rfl⟩
  have hw0 : ∀ γ, w (x γ) ≠ 0 := fun γ => mul_ne_zero (h_step_1004 γ 0) (h_step_1004 γ 1)
  have h_step_34929 : ∀ n, w ^ n ∈ aux_decl_58 Λ η n := fun n => by
    induction n with
    | zero => exact pow_zero w ▸ Submodule.subset_span ⟨_, _, aux_lem_18353, aux_lem_18353, (mul_one 1).symm⟩
    | succ n ih => rw [pow_succ]; exact hmul n 1 _ ih _ hw
  set W : Γ → AuxNs4335 ℂ := fun γ => (aux_sym_3864 (x γ) w)⁻¹
  have hW : ∀ γ, aux_sym_3864 (x γ) w * W γ = 1 := fun γ =>
    MvPowerSeries.mul_inv_cancel _ (by rw [eq_of_complex_lem_436]; exact hw0 γ)
  have h_step_30850 : ∀ γ, constantCoeff (W γ) ≠ 0 := fun γ h0 => by
    have := congrArg constantCoeff (hW γ)
    rw [map_mul, h0, mul_zero, map_one] at this
    exact zero_ne_one this
  refine ⟨fun N => ⟨w ^ N, h_step_34929 N, fun γ => by rw [Pi.pow_apply]; exact pow_ne_zero _ (hw0 γ)⟩, fun M => ?_⟩
  set V := submoduleLinearMapComplexDef_4 Λ η x W aux_sym_6436 he
  have one : ∀ n, (1 : Γ → AuxNs4335 ℂ) ∈ V n := fun n => ⟨w ^ n, h_step_34929 n, funext fun γ => by
    rw [Pi.one_apply, eq_of_complex_lem_967 aux_sym_6436 _ (he 1 w hw), ← mul_pow, hW, one_pow]⟩
  have mul : ∀ {a b : ℕ} {u v : Γ → AuxNs4335 ℂ}, u ∈ V a → v ∈ V b → u * v ∈ V (a + b) := by
    rintro a b _ _ ⟨h₁, m₁, rfl⟩ ⟨h₂, m₂, rfl⟩
    exact ⟨h₁ * h₂, hmul a b _ m₁ _ m₂, funext fun γ => by
      simp only [Pi.mul_apply]; rw [aux_lem_29262 aux_sym_6436 _ (he a _ m₁) (he b _ m₂), pow_add]; ring⟩
  have hψ : ∀ c (D : Finset ℂ), ∃ ψ : ℂ → ℂ, AuxNs6166 Λ η 2 ψ ∧ ψ c = 0 ∧ deriv ψ c ≠ 0 ∧
      ∀ d ∈ D, d - c ∉ Λ.lattice → ψ d ≠ 0 := fun c D => by
    obtain ⟨b, b', h_step_51704⟩ := aux_lem_29737 Λ c (insert c D)
    refine ⟨complexProdDef_8 θ ![c, b, b', -(c + b + b')], of_complex_sum_lem hθ rfl _ (by simp [Fin.sum_univ_four]),
      ?_, ?_, fun d hd hdc => (iff_of_complex_lem_41 hθ _ _).2 fun j => ?_⟩
    · by_contra aux_sym_8036
      exact (iff_of_complex_lem_41 hθ _ _).1 aux_sym_8036 0 (by simp)
    · have hc := h_step_51704 c (Finset.mem_insert_self c D)
      simpa using deriv_ne_zero_of_linear_map_complex_lem hθ ![c, b, b', -(c + b + b')] fun j => by
        fin_cases j
        · simpa using hc.1
        · simpa using hc.2.1
        · simpa using hc.2.2
    · have hd' := h_step_51704 d (Finset.mem_insert_of_mem hd)
      fin_cases j
      · simpa using hdc
      · simpa using hd'.1
      · simpa using hd'.2.1
      · simpa using hd'.2.2
  have sep : ∀ γ γ', γ' ≠ γ → ∃ n, ∃ v ∈ V n, constantCoeff (v γ') = 0 ∧ constantCoeff (v γ) ≠ 0 := by
    intro γ γ' aux_sym_8036
    obtain ⟨i, hi⟩ : ∃ i, x γ i - x γ' i ∉ Λ.lattice := by
      by_contra hcon
      push Not at hcon
      exact aux_sym_8036 (hx γ γ' hcon).symm
    obtain ⟨ψ, hψs, h_step_20513, -, h_step_32322⟩ := hψ (x γ' i) {x γ i}
    refine ⟨2, _, ⟨_, aux_lem_49 hψs hχ i, rfl⟩, ?_, ?_⟩
    · simp [eq_of_complex_lem_436, h_step_20513]
    · simp only [map_mul, map_pow, eq_of_complex_lem_436]
      exact mul_ne_zero (mul_ne_zero (h_step_32322 _ (Finset.mem_singleton_self _) hi) (h_step_30991 γ i.rev)) (pow_ne_zero 2 (h_step_30850 γ))
  have gen : ∀ γ i, ∃ n, ∃ v ∈ V n, ∃ d : ℂ, d ≠ 0 ∧ v γ ∈ maximalIdeal (AuxNs4335 ℂ) ∧
      v γ - d • X i ∈ maximalIdeal (AuxNs4335 ℂ) ^ 2 := by
    intro γ i
    obtain ⟨ψ, hψs, h_step_20513, hψ', -⟩ := hψ (x γ i) ∅
    set F := aux_sym_3864 (x γ) fun z => ψ (z i)
    set G := aux_sym_3864 (x γ) fun z => χ (z i.rev)
    have h_step_31635 : aux_sym_3864 (x γ) (fun z => ψ (z i) * χ (z i.rev)) = F * G :=
      aux_lem_29262 aux_sym_6436 _ (complex_mem_of_deriv_lem_2 hψs.1 i) (complex_mem_of_deriv_lem_2 hχ.1 i.rev)
    have hF0 : constantCoeff F = 0 := by rw [eq_of_complex_lem_436]; exact h_step_20513
    have h_step_44191 : F - deriv ψ (x γ i) • X i ∈ maximalIdeal (AuxNs4335 ℂ) ^ 2 :=
      complex_mem_of_coeff_lem ol hF0 fun j => by rw [coeff_eq_of_complex_lem_8, deriv_eq_of_complex_lem_29 hψs.1]
    refine ⟨2, _, ⟨_, aux_lem_49 hψs hχ i, rfl⟩, deriv ψ (x γ i) * constantCoeff (G * W γ ^ 2),
      mul_ne_zero hψ' ?_, ?_, ?_⟩
    · simp only [G, map_mul, map_pow, eq_of_complex_lem_436]
      exact mul_ne_zero (h_step_30991 γ i.rev) (pow_ne_zero 2 (h_step_30850 γ))
    · rw [h_step_31635, mul_assoc]
      exact Ideal.mul_mem_right _ _ (aux_iff_lem_5.2 hF0)
    · rw [h_step_31635, mul_assoc]
      exact complex_mem_lem_54 h_step_44191
  obtain ⟨L, hL⟩ := aux_lem_8729 V one mul ol sep gen M
  refine ⟨L, fun y => ?_⟩
  obtain ⟨_, ⟨h, hh, rfl⟩, aux_sym_6589⟩ := hL fun γ => y γ * W γ ^ L
  refine ⟨h, hh, fun γ => (complex_iff_lem_34 ol).1 ?_⟩
  have hp : (aux_sym_3864 (x γ) w * W γ) ^ L = 1 := by rw [hW γ, one_pow]
  rw [show aux_sym_3864 (x γ) h - y γ = (aux_sym_3864 (x γ) h * W γ ^ L - y γ * W γ ^ L) * aux_sym_3864 (x γ) w ^ L by
    linear_combination (-(aux_sym_3864 (x γ) h - y γ)) * hp]
  exact Ideal.mul_mem_right _ _ (aux_sym_6589 γ)

end AuxNs3019.AuxNs6114
