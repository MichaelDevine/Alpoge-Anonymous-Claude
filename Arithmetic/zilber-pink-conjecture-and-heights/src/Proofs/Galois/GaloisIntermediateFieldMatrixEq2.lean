import Mathlib
import Proofs.Galois.GaloisIntermediateFieldMatrix
set_option autoImplicit false

noncomputable section
namespace aux_sym_2859
open Matrix Complex

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma aux_eq_lem_2887 (z : ℤ) : aux_sym_2758 z = 1 := by
  rw [aux_sym_2758, show 2 * (Real.pi : ℂ) * I * ((z : ℝ) : ℂ) = z * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I z

private lemma aux_eq_lem_15002 (t : ℝ) (q : ℕ) : aux_sym_2758 t ^ q = aux_sym_2758 (q * t) := by
  rw [aux_sym_2758, aux_sym_2758, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma norm_eq_lem_101 (t : ℝ) : ‖aux_sym_2758 t‖ = 1 := by
  rw [aux_sym_2758, show 2 * (Real.pi : ℂ) * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

omit [DecidableEq ι] in
private lemma aux_eq_lem_2454 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    aux_sym_1914 E J (c • x) = c ^ 2 * aux_sym_1914 E J x := by
  simp only [aux_sym_1914, aux_sym_165, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

omit [DecidableEq ι] in
private lemma complex_eq_of_matrix_lem_48 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) {N : ℕ} (hN : 0 < N) (a b : ι → ℤ) :
    ∃ ζ : ℂ, ζ ^ (2 * N ^ 2) = 1 ∧ aux_sym_1065 E (aux_sym_53 N a) θ (aux_sym_53 N b) = ζ * θ (aux_sym_53 N (a + b)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hfr : ∀ c : ι → ℤ, aux_sym_53 N c = (1 / (N : ℝ)) • aux_sym_529 c := by
    intro c; funext i; simp only [aux_sym_53, aux_sym_529, Pi.smul_apply, smul_eq_mul]; ring
  have hint : aux_sym_529 a ⬝ᵥ (E.map (Int.cast : ℤ → ℝ)) *ᵥ aux_sym_529 b = ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
    simp [aux_sym_529, dotProduct, mulVec, Int.cast_sum, Int.cast_mul]
  have hom : aux_sym_165 E (aux_sym_53 N a) (aux_sym_53 N b) = (1 / (N : ℝ)) ^ 2 * ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
    rw [aux_sym_165, hfr, hfr, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hint, smul_eq_mul,
      smul_eq_mul]
    ring
  refine ⟨aux_sym_2758 (aux_sym_165 E (aux_sym_53 N a) (aux_sym_53 N b) / 2), ?_, ?_⟩
  · rw [aux_eq_lem_15002, hom, show ((2 * N ^ 2 : ℕ) : ℝ) * ((1 / (N : ℝ)) ^ 2 * ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) / 2) =
      ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) by push_cast; field_simp, aux_eq_lem_2887]
  · rw [aux_sym_1065, add_comm (aux_sym_53 N b)]
    congr 2
    funext i
    simp only [aux_sym_53, Pi.add_apply]
    push_cast
    ring

omit [DecidableEq ι] in
private lemma norm_exp_le_of_intermediate_field_lem {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ} {η : ℝ}
    (hD : AuxNs188 k θ η) (y x : ι → ℝ) : ‖aux_sym_1065 E y θ x‖ ≤ Real.exp η := by
  rw [aux_sym_1065, norm_mul, norm_eq_lem_101, one_mul]
  exact hD.sup _

omit [DecidableEq ι] in
private lemma of_intermediate_field_matrix_lem_2 {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ}
    {η : ℝ} (hD : AuxNs188 k θ η) {N : ℕ} (hN : 0 < N) (a b : ι → ℤ) :
    IsIntegral ℤ (aux_sym_1065 E (aux_sym_53 N a) θ (aux_sym_53 N b)) := by
  obtain ⟨ζ, hζ, he⟩ := complex_eq_of_matrix_lem_48 E θ hN a b
  rw [he]
  refine IsIntegral.mul (IsIntegral.of_pow (n := 2 * N ^ 2) (by positivity) ?_) (hD.int N _ hN)
  rw [hζ]
  exact isIntegral_one

omit [DecidableEq ι] in
private lemma norm_exp_le_of_intermediate_field_lem_3 {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ}
    {η : ℝ} (hD : AuxNs188 k θ η) {N : ℕ} (hN : 0 < N) (σ : ℂ ≃+* ℂ) (a b : ι → ℤ) :
    ‖σ (aux_sym_1065 E (aux_sym_53 N a) θ (aux_sym_53 N b))‖ ≤ Real.exp η := by
  obtain ⟨ζ, hζ, he⟩ := complex_eq_of_matrix_lem_48 E θ hN a b
  have h1 : ‖σ ζ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) (by positivity)
  rw [he, map_mul, norm_mul, h1, one_mul]
  exact hD.conj σ N _ hN

private lemma finrank_card_le_of_galois_lem (k K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    [IsGalois ℚ K] (h_step_54400 : k ≤ K) (H : Subgroup (K ≃ₐ[ℚ] K))
    (hH : ∀ σ : K ≃ₐ[ℚ] K, (∀ x : K, (x : ℂ) ∈ k → σ x = x) → σ ∈ H) :
    Module.finrank ℚ K ≤ Module.finrank ℚ k * Nat.card H := by
  have := AlgEquiv.fintype ℚ K
  set k' : IntermediateField ℚ K := IntermediateField.restrict h_step_54400
  have hk' : Module.finrank ℚ k' = Module.finrank ℚ k :=
    (IntermediateField.restrictAlgEquiv h_step_54400).toLinearEquiv.finrank_eq.symm
  have hfix : k'.fixingSubgroup ≤ H := fun σ hσ =>
    hH σ fun x hx => hσ ⟨x, (IntermediateField.mem_restrict h_step_54400 x).mpr hx⟩
  rw [← Module.finrank_mul_finrank ℚ k' K, hk', ← IsGalois.card_fixingSubgroup_eq_finrank k']
  exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hfix)

private lemma norm_exp_le_of_intermediate_field_lem_2 (hA1 : AuxNs76) (aux_sym_5044 : aux_sym_8971) {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ} {η : ℝ} (h_step_6216 : aux_sym_4578 E J θ) (hD : AuxNs188 k θ η)
    {r : ℕ} (Y : Fin r → ι → ℝ) (ξ : Fin r → ℂ) (p w : ι → ℝ) (hw : 0 < aux_sym_1914 E J w)
    (h0 : ∀ j : ℤ, ∑ i, ξ i * aux_sym_1065 E (Y i) θ (p + (j : ℝ) • w) = 0) (t : ℝ) :
    ‖∑ i, ξ i * aux_sym_1065 E (Y i) θ (p + t • w)‖ ≤
      3 * Real.exp (-1 / (90 * aux_sym_1914 E J w)) * (Real.exp η * ∑ i, ‖ξ i‖) := by
  obtain ⟨-, h_step_19766, hsum⟩ := hA1 ι E J
  have hf : aux_sym_8435 E J fun x => ∑ i, ξ i * aux_sym_1065 E (Y i) θ x :=
    hsum r ξ (fun i => aux_sym_1065 E (Y i) θ) fun i => h_step_19766 (Y i) θ h_step_6216.aux_sym_5811
  have hβ : ∀ x, ‖∑ i, ξ i * aux_sym_1065 E (Y i) θ x‖ ≤ Real.exp η * ∑ i, ‖ξ i‖ := by
    intro x
    calc ‖∑ i, ξ i * aux_sym_1065 E (Y i) θ x‖ ≤ ∑ i, ‖ξ i * aux_sym_1065 E (Y i) θ x‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖ξ i‖ * Real.exp η := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_exp_le_of_intermediate_field_lem hD _ _) (norm_nonneg _)
      _ = Real.exp η * ∑ i, ‖ξ i‖ := by rw [Finset.mul_sum]; simp_rw [mul_comm]
  calc ‖∑ i, ξ i * aux_sym_1065 E (Y i) θ (p + t • w)‖
      ≤ 3 * (Real.exp η * ∑ i, ‖ξ i‖) * Real.exp (-1 / (90 * aux_sym_1914 E J w)) :=
        aux_sym_5044 ι E J (fun x => ∑ i, ξ i * aux_sym_1065 E (Y i) θ x) _ p w hf hβ hw h0 t
    _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] in
private lemma aux_sym_3771 (N : ℕ) (a b : ι → ℤ) : aux_sym_27 N (a + b) = aux_sym_27 N a + aux_sym_27 N b := by
  funext i; simp [aux_sym_27]

omit [Fintype ι] [DecidableEq ι] in
private lemma aux_eq_lem_15284 (N : ℕ) (z : ℤ) (a : ι → ℤ) : aux_sym_27 N (z • a) = z • aux_sym_27 N a := by
  funext i; simp [aux_sym_27]

omit [Fintype ι] [DecidableEq ι] in
private lemma aux_eq_lem_3598 (N c : ℕ) (a : ι → ℤ) : aux_sym_27 N (c • a) = c • aux_sym_27 N a := by
  funext i; simp [aux_sym_27]

omit [Fintype ι] [DecidableEq ι] in
private lemma aux_lem_14690 (N : ℕ) [NeZero (2 * N ^ 2)] (q : ι → ZMod (2 * N ^ 2)) :
    aux_sym_27 N (fun i => ((q i).val : ℤ)) = q := by
  funext i; simp [aux_sym_27]

theorem aux_lem_9553 : AuxNs76 → aux_sym_8971 → aux_sym_6350 → AuxNs335 → auxDef_11752 → auxDef_1825 → auxDef_14008 → aux_sym_2246 := by
  intro hA1 aux_sym_5044 aux_sym_4132 aux_sym_9197 aux_sym_6985 aux_sym_9870 aux_sym_9118 ι _ _ E J θ k _ η L N' M ω y h_step_6216 hD hN' hL hω h_step_2164 h_step_50758 hM
    hy hineq n
  obtain ⟨h_step_17488, hshift, h_step_35907⟩ := aux_sym_6985 ι E J θ h_step_6216
  obtain ⟨N, h_step_50861⟩ : ∃ N : ℕ, N = 2 ^ (n + 1) * M * N' := ⟨_, rfl⟩
  have hN : 0 < N := by rw [h_step_50861]; positivity
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨m, h_step_20199⟩ : ∃ m : ℕ, m = 2 ^ (n + 1) * N' := ⟨_, rfl⟩
  have h_step_52540 : Even N := ⟨2 ^ n * M * N', by rw [h_step_50861]; ring⟩
  have h_step_42370 : (N : ℝ) = 2 ^ (n + 1) * M * N' := by rw [h_step_50861]; push_cast; ring
  have h_step_53201 : (m : ℝ) = 2 ^ (n + 1) * N' := by rw [h_step_20199]; push_cast; ring
  have h_step_7053 : (0 : ℝ) < M := by exact_mod_cast hM
  have h_step_56083 : (0 : ℝ) < N' := by exact_mod_cast hN'
  set V : Set ℂ := Set.range (fun aux_sym_1303 : (ι → ZMod (2 * N ^ 2)) × (ι → ZMod (2 * N ^ 2)) =>
    AuxNs3026 E θ N aux_sym_1303.1 aux_sym_1303.2) ∪ {aux_sym_2758 (1 / (2 * N ^ 2))} with hV
  have h_step_20280 : V.Finite := (Set.finite_range _).union (Set.finite_singleton _)
  have h_step_25410 : ∀ x ∈ V, IsIntegral ℚ x := by
    rintro x (⟨⟨a, b⟩, rfl⟩ | hx)
    · exact (of_intermediate_field_matrix_lem_2 (E := E) hD hN _ _).tower_top
    · rw [Set.mem_singleton_iff.mp hx]
      refine IsIntegral.of_pow (n := 2 * N ^ 2) (by positivity) ?_
      have h1 : ((2 * N ^ 2 : ℕ) : ℝ) * (1 / (2 * (N : ℝ) ^ 2)) = ((1 : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [aux_eq_lem_15002, h1, aux_eq_lem_2887]
      exact isIntegral_one
  obtain ⟨K, h_step_42755, h_step_41372, h_step_54400, hVK, aux_sym_9549⟩ := aux_sym_9197 k V h_step_20280 h_step_25410
  have := h_step_42755
  have := h_step_41372
  have h_step_47670 : ∀ a b, AuxNs3026 E θ N a b ∈ K := fun a b => hVK (Or.inl ⟨(a, b), rfl⟩)
  have h_step_46650 : aux_sym_2758 (1 / (2 * N ^ 2)) ∈ K := hVK (Or.inr rfl)
  obtain ⟨𝒢, h_step_2442, h𝒢⟩ := aux_sym_9870 ι E J θ k K η N m L h_step_47670 h_step_6216 hD hN h_step_52540 h_step_54400 h_step_46650 aux_sym_9549 h_step_50758
  let _ : DistribMulAction ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))
      (ι → ZMod (2 * N ^ 2)) := LinearEquiv.applyDistribMulAction
  let _ : DistribMulAction 𝒢 (ι → ZMod (2 * N ^ 2)) :=
    DistribMulAction.compHom _ ((MonoidHom.snd _ _).comp 𝒢.subtype)
  let aux_sym_6089 : (ι → ℤ) →+ (ι → ZMod (2 * N ^ 2)) :=
    { toFun := fun a => aux_sym_27 N (m • a)
      map_zero' := by funext i; simp [aux_sym_27]
      map_add' := fun a b => by rw [smul_add, aux_sym_3771] }
  let S₀ : AddSubgroup (ι → ZMod (2 * N ^ 2)) := L.map aux_sym_6089
  let w : ι → ZMod (2 * N ^ 2) := aux_sym_27 N ((2 * N') • ω)
  let Φ : (ι → ZMod (2 * N ^ 2)) → (ι → ZMod (2 * N ^ 2)) → K := fun a b => ⟨AuxNs3026 E θ N a b, h_step_47670 a b⟩
  have hΦ : ∀ a c : ι → ℤ, (Φ (aux_sym_27 N a) (aux_sym_27 N c) : ℂ) = aux_sym_1065 E (aux_sym_53 N a) θ (aux_sym_53 N c) :=
    fun a c => h_step_17488 N hN a c
  choose b hb using fun i => h_step_35907 L N' (y i) hN' hL (hy i)
  let y' : Fin (2 * M ^ Fintype.card ι + 1) → ι → ZMod (2 * N ^ 2) :=
    fun i => aux_sym_27 N ((2 ^ (n + 1) * M) • b i)
  have hy' : ∀ i c, (Φ (y' i) (aux_sym_27 N c) : ℂ) = aux_sym_1065 E (y i) θ (aux_sym_53 N c) := by
    intro i c
    rw [hΦ, hb i]
    congr 1
    funext l
    simp only [aux_sym_53, Pi.smul_apply, nsmul_eq_mul]
    rw [h_step_42370]; push_cast; field_simp
  let ω' : ι → ℝ := (1 / M : ℝ) • aux_sym_529 ω
  have h_step_22505 : 0 < aux_sym_1914 E J ω' := by
    rw [aux_eq_lem_2454]
    refine mul_pos (by positivity) (h_step_6216.aux_sym_5331.pos _ fun h => h_step_2164 ?_)
    funext l; simpa [aux_sym_529] using congr_fun h l
  let ε : ℝ := 3 * Real.exp (-1 / (90 * aux_sym_1914 E J ω'))
  have hstab : ∀ γ : 𝒢, ∀ x ∈ S₀, γ • x ∈ S₀ := by
    rintro γ x ⟨a, ha, rfl⟩
    obtain ⟨a', ha', he⟩ := (h𝒢 γ γ.2).1 a ha
    exact ⟨a', ha', he.symm⟩
  have hw : 2 ^ n • w ∈ S₀ := by
    refine ⟨ω, hω, ?_⟩
    show aux_sym_27 N (m • ω) = 2 ^ n • aux_sym_27 N ((2 * N') • ω)
    rw [aux_eq_lem_3598, aux_eq_lem_3598, smul_smul, h_step_20199]
    congr 1; ring
  have aux_sym_8921 : Module.finrank ℚ K ≤
      Module.finrank ℚ k * Nat.card ((MonoidHom.fst _ _).comp 𝒢.subtype).range := by
    refine finrank_card_le_of_galois_lem k K h_step_54400 _ fun σ hσ => ?_
    obtain ⟨u, hu⟩ := h_step_2442 σ hσ
    exact ⟨⟨(σ, u), hu⟩, rfl⟩
  have hint : ∀ a b, IsIntegral ℤ (Φ a b) := by
    intro a b
    have h := of_intermediate_field_matrix_lem_2 (E := E) hD hN (fun l => ((a l).val : ℤ)) (fun l => ((b l).val : ℤ))
    exact (isIntegral_algHom_iff (K.val.restrictScalars ℤ) Subtype.val_injective).mp h
  have hconj : ∀ (σ : K ≃ₐ[ℚ] K) a b, ‖(σ (Φ a b) : ℂ)‖ ≤ Real.exp η := by
    intro σ a b
    obtain ⟨σ', hσ'⟩ := aux_sym_9549 σ
    rw [← hσ']
    exact norm_exp_le_of_intermediate_field_lem_3 hD hN σ' _ _
  have h_step_43967 : ∀ (γ : 𝒢) a, ∃ (a' : ι → ZMod (2 * N ^ 2)) (c : ℂ), ‖c‖ = 1 ∧
      ∀ b, (((MonoidHom.fst _ _).comp 𝒢.subtype) γ (Φ a b) : ℂ) = c * Φ a' (γ • b) :=
    fun γ a => (h𝒢 γ γ.2).2 a
  have aux_sym_6647 : ∀ (a : Fin (2 * M ^ Fintype.card ι + 1) → ι → ZMod (2 * N ^ 2))
      (ξ : Fin (2 * M ^ Fintype.card ι + 1) → ℂ) (q : ι → ZMod (2 * N ^ 2)) (j : ℤ),
      (∀ x ∈ S₀, ∑ i, ξ i * Φ (a i) (q + x) = 0) →
        ‖∑ i, ξ i * Φ (a i) (q + j • w)‖ ≤ ε * (Real.exp η * ∑ i, ‖ξ i‖) := by
    intro a ξ q j h
    have key : ∀ c : ι → ℤ, ∑ i, ξ i * (Φ (a i) (q + aux_sym_27 N c) : ℂ) =
        ∑ i, ξ i * aux_sym_1065 E (aux_sym_53 N fun l => ((a i l).val : ℤ)) θ (aux_sym_53 N ((fun l => ((q l).val : ℤ)) + c)) := by
      intro c
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hΦ, aux_sym_3771, aux_lem_14690, aux_lem_14690]
    have h0 : ∀ j' : ℤ, ∑ i, ξ i * aux_sym_1065 E (aux_sym_53 N fun l => ((a i l).val : ℤ)) θ
        (aux_sym_53 N (fun l => ((q l).val : ℤ)) + (j' : ℝ) • ω') = 0 := by
      intro j'
      have := h (aux_sym_27 N (m • (j' • ω))) ⟨j' • ω, zsmul_mem hω j', rfl⟩
      rw [key] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      funext l
      simp only [aux_sym_53, aux_sym_529, ω', Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      push_cast; simp only [h_step_42370, h_step_53201]; field_simp
    have hbound := norm_exp_le_of_intermediate_field_lem_2 hA1 aux_sym_5044 h_step_6216 hD (fun i => aux_sym_53 N fun l => ((a i l).val : ℤ)) ξ
      (aux_sym_53 N fun l => ((q l).val : ℤ)) ω' h_step_22505 h0 ((j : ℝ) / 2 ^ n)
    have hq : q + j • w = q + aux_sym_27 N ((j * (2 * N' : ℕ)) • ω) := by
      show q + j • aux_sym_27 N ((2 * N') • ω) = _
      rw [aux_eq_lem_15284, aux_eq_lem_3598, ← natCast_zsmul, ← mul_smul]
    have aux_sym_2202 : aux_sym_53 N ((fun l => ((q l).val : ℤ)) + (j * (2 * N' : ℕ)) • ω) =
        aux_sym_53 N (fun l => ((q l).val : ℤ)) + ((j : ℝ) / 2 ^ n) • ω' := by
      funext l
      simp only [aux_sym_53, aux_sym_529, ω', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; simp only [h_step_42370]; field_simp; ring
    rw [hq, key, aux_sym_2202]
    exact hbound
  have hP : ∃ P : Finset (ι → ZMod (2 * N ^ 2)), P.card ≤ M ^ Fintype.card ι ∧ ∀ x ∈ S₀,
      ∃ p ∈ P, ∃ c : ℂ, ∀ i, (Φ (y' i) x : ℂ) = c * Φ (y' i) p := by
    obtain ⟨P₀, h_step_4268, hP₀⟩ := (aux_sym_9118 ι).1 L M hM
    refine ⟨P₀.image aux_sym_6089, Finset.card_image_le.trans h_step_4268, ?_⟩
    rintro x ⟨a, ha, rfl⟩
    obtain ⟨p, hp, b', hb', rfl⟩ := hP₀ a ha
    obtain ⟨c, hc⟩ := hshift L (aux_sym_53 N (m • p)) b' hb'
    refine ⟨aux_sym_6089 p, Finset.mem_image_of_mem _ hp, c, fun i => ?_⟩
    show (Φ (y' i) (aux_sym_27 N (m • (p + M • b'))) : ℂ) = c * Φ (y' i) (aux_sym_27 N (m • p))
    rw [hy', hy', ← hc (y i) (hy i)]
    congr 1
    funext l
    simp only [aux_sym_53, aux_sym_529, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    push_cast; simp only [h_step_42370, h_step_53201]; field_simp
  have aux_sym_5417 : 2 * ((2 ^ Fintype.card ι : ℕ) : ℝ) * (Module.finrank ℚ k : ℝ) *
      Real.log ((2 * ((M ^ Fintype.card ι : ℕ) : ℝ) + 1) * Real.exp η) < -Real.log ε := by
    have hs : 0 < aux_sym_1914 E J (aux_sym_529 ω) := by
      have h := h_step_22505
      rw [aux_eq_lem_2454] at h
      exact pos_of_mul_pos_right h (by positivity)
    have e1 : Real.log ((2 * ((M ^ Fintype.card ι : ℕ) : ℝ) + 1) * Real.exp η) =
        Real.log (2 * (M : ℝ) ^ Fintype.card ι + 1) + η := by
      rw [Real.log_mul (by positivity) (Real.exp_pos η).ne', Real.log_exp]
      push_cast
      ring
    have e2 : -Real.log ε = (M : ℝ) ^ 2 / (90 * aux_sym_1914 E J (aux_sym_529 ω)) - Real.log 3 := by
      show -Real.log (3 * Real.exp (-1 / (90 * aux_sym_1914 E J ((1 / M : ℝ) • aux_sym_529 ω)))) = _
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, aux_eq_lem_2454]
      field_simp
      ring
    rw [e1, e2]
    push_cast
    linarith
  have : Finite (K ≃ₐ[ℚ] K) := by
    have := AlgEquiv.fintype ℚ K
    infer_instance
  have : Finite ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2))) :=
    Finite.of_injective (fun e => (e : (ι → ZMod (2 * N ^ 2)) → ι → ZMod (2 * N ^ 2)))
      fun _ _ h => LinearEquiv.ext (congr_fun h)
  obtain ⟨ξ, h_step_12211, hξ⟩ := aux_sym_4132 K (ι → ZMod (2 * N ^ 2)) 𝒢 (ι → ZMod (2 * N ^ 2))
    ((MonoidHom.fst _ _).comp 𝒢.subtype) S₀ w n (2 ^ Fintype.card ι) (Module.finrank ℚ k)
    (M ^ Fintype.card ι) Φ (Real.exp η) ε y' hstab hw ((aux_sym_9118 ι).2 N hN) aux_sym_8921
    (Real.one_le_exp hD.nonneg) (by positivity) hint hconj h_step_43967 aux_sym_6647 hP aux_sym_5417
  refine ⟨ξ, h_step_12211, fun j a ha => ?_⟩
  have h := hξ (aux_sym_6089 (M • a)) ⟨M • a, nsmul_mem ha M, rfl⟩ (j * M)
  have hx : aux_sym_6089 (M • a) + (j * M) • w = aux_sym_27 N (m • M • a + (j * M * (2 * N' : ℕ)) • ω) := by
    show aux_sym_27 N (m • M • a) + (j * M) • aux_sym_27 N ((2 * N') • ω) = _
    rw [aux_sym_3771]
    congr 1
    rw [aux_eq_lem_15284, aux_eq_lem_3598, ← natCast_zsmul, ← mul_smul]
  rw [hx] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy']
  congr 2
  funext l
  simp only [aux_sym_53, aux_sym_529, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  push_cast; simp only [h_step_42370, h_step_53201]; field_simp; ring

end aux_sym_2859
