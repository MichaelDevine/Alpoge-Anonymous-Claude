module
public import Proofs.NumberField.NumberFieldPowerSeriesMatrixEq

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open AuxNs3019.NumberFieldPowerSeriesNs
open scoped MatrixGroups ModularForm

theorem aux_lem_1828 : auxDef_7320 := by
  classical
  intro hMod hInt h_step_2472 h_step_40647 aux_sym_9179 h_step_47516 h_step_18378 h_step_11635 p n s k _ κ ρ S J a b c F _ _ φ j x y τ w hp hT
    hκ hρ hc ha hb haJ h_step_47458 hlead hj hx hy h_step_52772 h_step_38512 hxw hyw aux_sym_6647
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : 0 < p := by omega
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  set M : ℕ := p ^ 8 with hM
  have aux_sym_7333 : M ≠ 0 := by positivity
  obtain ⟨L, v, aux_sym_6589, h_step_18507, h_step_15917, hint, aux_sym_1515⟩ := h_step_47516 F φ w M (Nat.one_le_iff_ne_zero.mpr aux_sym_7333)
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / M) with hζ
  have h_step_37783 : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M aux_sym_7333
  have h_step_50794 : ζ ∈ L := h_step_15917 ζ h_step_37783.pow_eq_one
  set h_step_1902 : L := ⟨ζ, h_step_50794⟩
  have h_step_6385 : IsPrimitiveRoot h_step_1902 M := IsPrimitiveRoot.coe_submonoidClass_iff.mp h_step_37783
  have h_step_15210 : v h_step_1902 = 1 := aux_eq_lem_12118 v aux_sym_7333 h_step_6385.pow_eq_one
  have h_step_16891 : h_step_1902 ≠ 0 := h_step_6385.ne_zero aux_sym_7333
  have hvp : v (p : L) = 1 := (aux_sym_1515 (p : F) (p : L) (by simp)).2 h_step_38512
  have h_step_12914 : v (M : L) = 1 := by simp [hM, hvp]
  have hpL : (p : L) ≠ 0 := fun h => by simp [h] at hvp
  have h_step_35904 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  have h_step_53997 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L := by
    apply h_step_15917
    rw [hM, pow_succ', pow_mul, h_step_35904, one_pow]
  have h_step_29060 : ∀ b : aux_sym_540 p, (b : ℂ) ∈ L := by
    have hle : aux_sym_540 p ≤ L.toSubring := by
      unfold aux_sym_540
      exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr h_step_53997)
    exact fun b => hle b.2
  have h_step_22187 : ∀ b : aux_sym_540 p, IsIntegral ℤ (b : ℂ) := by
    have hi : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) :=
      IsIntegral.of_pow hp0 (by rw [h_step_35904]; exact isIntegral_one)
    have hle : aux_sym_540 p ≤ (integralClosure ℤ ℂ).toSubring := by
      unfold aux_sym_540
      exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hi)
    exact fun b => hle b.2
  set B := subringDef_21 v aux_sym_6589 with hB
  have h_step_2103 : ∀ i : ℕ, ((p : L) ^ i)⁻¹ ∈ B := fun i => by
    change v _ ≤ 1
    rw [map_inv₀, map_pow, hvp, one_pow, inv_one]
  have h_step_27331 : ∀ b : aux_sym_540 p, (⟨b, h_step_29060 b⟩ : L) ∈ B := fun b => hint _ (h_step_22187 b)
  have h_step_23433 : ∀ i : ℕ, h_step_1902 ^ i ∈ B := fun i => by
    change v _ ≤ 1
    rw [map_pow, h_step_15210, one_pow]
  obtain ⟨K, _, χ, hχ⟩ := h_step_11635 p L v aux_sym_6589 h_step_29060 hint
  have h_step_999 : χ (p : aux_sym_540 p) ≠ 0 := by
    intro h
    rw [hχ (p : aux_sym_540 p) (p : L) (by simp), hvp] at h
    exact lt_irrefl _ h
  choose aux_sym_822 hc1 aux_sym_514 hc3 h_step_8279 using fun γ : SL(2, ZMod p) => h_step_40647 p n s k κ ρ S γ hMod hp hT hκ hρ
  set t : ℕ := (n + p * s) / 24 with ht
  let aux_sym_9065 : SL(2, ZMod p) → ℕ → (Fin 3 → ZMod p) → L := fun γ m z =>
    ((p : L) ^ 6)⁻¹ * ⟨(p : ℂ) ^ 6 * aux_sym_822 γ m z, h_step_29060 ⟨_, aux_sym_514 γ m z⟩⟩
  have aux_sym_10160 : ∀ γ m z, ((aux_sym_9065 γ m z : L) : ℂ) = aux_sym_822 γ m z := by
    intro γ m z
    simp only [aux_sym_9065]
    push_cast
    field_simp
  have h_step_7592 : ∀ γ m z, aux_sym_9065 γ m z ∈ B := fun γ m z => B.mul_mem (h_step_2103 6) (h_step_27331 ⟨_, aux_sym_514 γ m z⟩)
  let h_step_442 := {γ : SL(2, ZMod p) // ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0}
  have h_step_23300 : ∀ i : h_step_442, ∃ z, v (aux_sym_9065 i.1 t z) = 1 := by
    intro i
    obtain ⟨z, hz⟩ := hlead i.1 i.2 K χ (fun z => ⟨(p : ℂ) ^ 6 * aux_sym_822 i.1 t z, aux_sym_514 i.1 t z⟩) h_step_999
      (fun z => by
        change (p : ℂ) ^ 6 * aux_sym_822 i.1 t z = _
        rw [h_step_8279 i.1 z])
    refine ⟨z, ?_⟩
    have h1 : v ⟨(p : ℂ) ^ 6 * aux_sym_822 i.1 t z, h_step_29060 ⟨_, aux_sym_514 i.1 t z⟩⟩ = 1 :=
      le_antisymm (hint _ (h_step_22187 ⟨_, aux_sym_514 i.1 t z⟩)) (not_lt.mp fun h => hz ((hχ _ _ rfl).mpr h))
    simp only [aux_sym_9065, map_mul, map_inv₀, map_pow, hvp, one_pow, inv_one, one_mul, h1]
  have h_step_49805 : Fintype.card SL(2, ZMod p) ≤ p ^ 4 := by
    calc Fintype.card SL(2, ZMod p) ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
          Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g : Fin 2 → Fin 2 → ZMod p))
            Subtype.val_injective
      _ = p ^ 4 := by simp [ZMod.card]; ring
  have h_step_32069 : Fintype.card h_step_442 * Fintype.card (Fin 3 → ZMod p) < M := by
    have h2 : Fintype.card (Fin 3 → ZMod p) = p ^ 3 := by simp [ZMod.card]
    calc _ ≤ p ^ 4 * p ^ 3 := by
          rw [h2]; exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans h_step_49805)
      _ < p ^ 8 := by rw [← pow_add]; exact Nat.pow_lt_pow_right hp1 (by norm_num)
  obtain ⟨e, he⟩ := h_step_18378 L v h_step_442 (Fin 3 → ZMod p) (fun i z => aux_sym_9065 i.1 t z) M h_step_1902 aux_sym_6589 h_step_6385 h_step_12914
    h_step_32069 (fun i z => h_step_7592 i.1 t z) h_step_23300
  let h_step_19017 : SL(2, ZMod p) → L := fun γ => ∑ z, h_step_1902 ^ e z * aux_sym_9065 γ t z
  have h_step_49830 : ∀ γ, h_step_19017 γ ∈ B := fun γ =>
    B.sum_mem fun z _ => B.mul_mem (h_step_23433 _) (h_step_7592 γ t z)
  obtain ⟨q, hq⟩ : 24 ∣ n + p * s := by
    rcases hT with ⟨hn, h_step_21241, ⟨h3, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩⟩ <;> omega
  have aux_sym_8012 : t = q := by rw [ht, hq]; omega
  set r : ℕ := (n + p * s) / 2 with hr
  have hrq : r = 12 * q := by rw [hr, hq]; omega
  have h_step_8955 : n ≤ 19 := by rcases hT.1 with h | h | h | h <;> omega
  set m' : ℕ := (p - n) / 2 + 1 with hm'
  let aux_sym_2846 : L := ⟨φ x, h_step_18507 x⟩
  let aux_sym_3518 : L := ⟨φ j, h_step_18507 j⟩
  have h_step_20349 : 1 < v aux_sym_3518 := (aux_sym_1515 j aux_sym_3518 rfl).1 h_step_52772
  have h_step_34028 : aux_sym_3518 ≠ 0 := fun h => by rw [h, map_zero] at h_step_20349; linarith
  have hvx : v aux_sym_2846 < 1 := by
    by_cases hx0 : x = 0
    · have : aux_sym_2846 = 0 := by ext; simp [aux_sym_2846, hx0]
      rw [this, map_zero];      norm_num
    · have hinv : 1 < w.valuation F x⁻¹ := by
        rw [map_inv₀]
        exact (one_lt_inv₀ ((Valuation.pos_iff _).mpr hx0)).mpr hxw
      have h1 := (aux_sym_1515 x⁻¹ aux_sym_2846⁻¹ (by simp [aux_sym_2846])).1 hinv
      have h_step_51173 : aux_sym_2846 ≠ 0 := fun h => by rw [h, _root_.inv_zero, map_zero] at h1; linarith
      rw [map_inv₀] at h1
      exact (one_lt_inv₀ (v.pos h_step_51173)).mp h1
  let aux_sym_829 : L := aux_sym_2846 / aux_sym_3518 ^ (p - 1)
  have hvs : v aux_sym_829 < 1 := by
    have h1 : 1 ≤ v aux_sym_3518 ^ (p - 1) := one_le_pow₀ h_step_20349.le
    calc v aux_sym_829 = v aux_sym_2846 / v aux_sym_3518 ^ (p - 1) := by simp [aux_sym_829, map_div₀, map_pow]
      _ ≤ v aux_sym_2846 := div_le_self (v.nonneg _) h1
      _ < 1 := hvx
  have h_step_44300 : aux_sym_829 ∈ B := hvs.le
  let constL : SL(2, ZMod p) → L := fun γ =>
    (if (a ᵥ* γ.1) 0 = 0 then ((p : L) ^ 12)⁻¹ else 0) +
      (if (b ᵥ* γ.1) 0 = 0 then ((p : L) ^ 12)⁻¹ else 0)
  have h_step_4074 : ∀ γ, constL γ ∈ B := fun γ =>
    B.add_mem (by split_ifs; exacts [h_step_2103 12, B.zero_mem])
      (by split_ifs; exacts [h_step_2103 12, B.zero_mem])
  have h_step_4451 : ∀ (γ : SL(2, ZMod p)) (u : Fin 2 → ZMod p), u ≠ 0 → u ᵥ* γ.1 ≠ 0 := by
    intro γ u hu h
    apply hu
    have hγ : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have : (u ᵥ* γ.1) ᵥ* (γ⁻¹ : SL(2, ZMod p)).1 = 0 ᵥ* (γ⁻¹ : SL(2, ZMod p)).1 := by rw [h]
    rwa [Matrix.vecMul_vecMul, hγ, Matrix.vecMul_one, Matrix.zero_vecMul] at this
  have h_step_21078 : ∀ γ : SL(2, ZMod p), ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 = 0 →
      constL γ = ((p : L) ^ 12)⁻¹ := by
    intro γ h_step_42554
    have hγ : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hγ' : (γ⁻¹ : SL(2, ZMod p)).1 * γ.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h_step_1233 : ∀ (u : Fin 2 → ZMod p) (d : ZMod p), u ᵥ* J = d • u →
        (u ᵥ* γ.1) ᵥ* ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) = d • (u ᵥ* γ.1) := by
      intro u d hu
      rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hγ, Matrix.one_mul,
        ← Matrix.vecMul_vecMul, hu, Matrix.smul_vecMul]
    have aux_sym_8036 := h_step_4451 γ
    obtain ⟨h1, h2⟩ := eq_zero_of_matrix_zmod_lem_8 (by omega) _ (a ᵥ* γ.1) (b ᵥ* γ.1) c hc (aux_sym_8036 a ha)
      (aux_sym_8036 b hb) (h_step_1233 a c haJ) (h_step_1233 b (-c) h_step_47458)
    rcases h2 h_step_42554 with h | h
    · have h' : ¬ (b ᵥ* γ.1) 0 = 0 := fun h' => h1 ⟨h, h'⟩
      simp [constL, h, h']
    · have h' : ¬ (a ᵥ* γ.1) 0 = 0 := fun h' => h1 ⟨h', h⟩
      simp [constL, h, h']
  let h_step_7210 : SL(2, ZMod p) → Fin 2 → L := fun γ => ![h_step_19017 γ ^ (12 * p), constL γ - aux_sym_829]
  have h_step_16446 : ∀ γ i, v (h_step_7210 γ i) ≤ 1 := by
    intro γ i
    fin_cases i
    · exact B.pow_mem (h_step_49830 γ) _
    · exact B.sub_mem (h_step_4074 γ) h_step_44300
  have h_step_11101 : ∀ γ, ∃ i, v (h_step_7210 γ i) = 1 := by
    intro γ
    by_cases hg : ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0
    · refine ⟨0, ?_⟩
      change v (h_step_19017 γ ^ (12 * p)) = 1
      rw [map_pow, he ⟨γ, hg⟩, one_pow]
    · refine ⟨1, ?_⟩
      change v (constL γ - aux_sym_829) = 1
      have h_step_37256 : v ((p : L) ^ 12)⁻¹ = 1 := by rw [map_inv₀, map_pow, hvp, one_pow, inv_one]
      rw [h_step_21078 γ (not_not.mp hg), aux_eq_lem_1552 v aux_sym_6589 (by rw [h_step_37256]; exact hvs), h_step_37256]
  have h_step_7409 : Fintype.card SL(2, ZMod p) * Fintype.card (Fin 2) < M := by
    calc _ ≤ p ^ 4 * 2 := by rw [Fintype.card_fin]; exact Nat.mul_le_mul_right _ h_step_49805
      _ < p ^ 4 * p ^ 4 := Nat.mul_lt_mul_of_pos_left (by
          calc 2 < p := by omega
            _ ≤ p ^ 4 := Nat.le_self_pow (by norm_num) p) (by positivity)
      _ ≤ p ^ 8 := by rw [← pow_add]
  obtain ⟨f2, hf2⟩ := h_step_18378 L v SL(2, ZMod p) (Fin 2) h_step_7210 M h_step_1902 aux_sym_6589 h_step_6385 h_step_12914 h_step_7409 h_step_16446 h_step_11101
  let h_step_49829 : L := h_step_1902 ^ f2 1 * (h_step_1902 ^ f2 0)⁻¹
  have h_step_25583 : h_step_49829 ∈ B := B.mul_mem (h_step_23433 _) (by
    change v _ ≤ 1
    rw [map_inv₀, map_pow, h_step_15210, one_pow, inv_one])
  have aux_sym_6910 : ∀ γ, v (h_step_19017 γ ^ (12 * p) + h_step_49829 * (constL γ - aux_sym_829)) = 1 := by
    intro γ
    have h := hf2 γ
    rw [Fin.sum_univ_two] at h
    have heq : h_step_19017 γ ^ (12 * p) + h_step_49829 * (constL γ - aux_sym_829) =
        (h_step_1902 ^ f2 0)⁻¹ * (h_step_1902 ^ f2 0 * h_step_7210 γ 0 + h_step_1902 ^ f2 1 * h_step_7210 γ 1) := by
      simp only [h_step_7210, h_step_49829, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
    rw [heq, map_mul, h, mul_one, map_inv₀, map_pow, h_step_15210, one_pow, inv_one]
  let red : SL(2, ℤ) → SL(2, ZMod p) := fun γ =>
    SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  let f : SL(2, ℤ) → ℍ → ℂ := fun γ τ =>
    ∑ z, ζ ^ e z * ∑ h ∈ S, aux_sym_9481 ρ (h * red γ) (aux_sym_4133 κ s τ) z
  let c' : SL(2, ℤ) → ℕ → ℂ := fun γ m => ∑ z, ζ ^ e z * aux_sym_822 (red γ) m z
  have hsum : ∀ γ (τ : ℍ), HasSum (fun m => c' γ m * Function.Periodic.qParam p τ ^ m)
      (f γ τ) := by
    intro γ τ
    have := hasSum_sum (s := Finset.univ) fun z _ => (hc1 (red γ) τ z).mul_left (ζ ^ e z)
    convert this using 1
    funext m
    simp only [c', Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  have h_step_14951 : ∀ γ δ : SL(2, ℤ), f γ ∣[(k : ℤ)] δ = f (γ * δ) := by
    intro γ δ
    funext τ
    rw [ModularForm.SL_slash_apply]
    have hθ : ∀ y, aux_sym_4133 κ s (δ • τ) y * denom δ τ ^ (-(k : ℤ)) =
        aux_sym_9481 ρ (red δ) (aux_sym_4133 κ s τ) y := by
      intro y
      have := (hMod p n s k κ ρ hp hT hκ hρ).1 δ τ y
      simpa only [ModularForm.SL_slash_apply] using this
    simp only [f, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← eq_of_zmod_complex_lem_10]
    simp only [hθ]
    rw [eq_of_matrix_zmod_lem_83]
    simp [red, map_mul, mul_assoc]
  have h_step_40602 : ∀ γ ∈ CongruenceSubgroup.Gamma p, f γ = f 1 := by
    intro γ hγ
    have h1 : red γ = 1 := CongruenceSubgroup.Gamma_mem'.mp hγ
    have h2 : red 1 = 1 := map_one _
    simp only [f, h1, h2]
  obtain ⟨g₀, hg₀, h_step_239⟩ := aux_sym_9179 p (k : ℤ) f c' hp1.le hsum h_step_14951 h_step_40602
  obtain ⟨aux_sym_2110, h_step_8214, h_step_51831, h_step_36129, h_step_45117⟩ := h_step_2472 p (by omega)
  obtain ⟨P, aux_sym_2303, h_step_4562, h_step_38647, h_step_54718⟩ := power_series_complex_eq_lem_10 aux_sym_9179 p r (3 * m') hp1.le
  obtain ⟨Q, aux_sym_9092, h_step_18299, h_step_48582, h_step_43752⟩ :=
    power_series_complex_eq_lem_10 aux_sym_9179 p r (3 * (p - 1) + 3 * m') hp1.le
  have h_step_56046 : s = 1 ∧ k = 2 ∨ s = 17 ∧ k = 10 := by
    rcases hT.2.2 with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have h_step_30533 : ((12 * (p * k) : ℕ) : ℤ) = ((12 * p : ℕ) : ℤ) * (k : ℤ) := by push_cast; ring
  have h_step_35431 : 12 * (p * k) = r * 12 + 3 * m' * 4 + 12 * (p - 1) := by
    rcases h_step_56046 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h_step_2898 : 12 * (p * k) = r * 12 + (3 * (p - 1) + 3 * m') * 4 := by
    rcases h_step_56046 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h_step_18222 : ((12 * (p * k) : ℕ) : ℤ) =
      ((r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4) + ((12 * (p - 1) : ℕ) : ℤ) := by
    rw [h_step_35431]; push_cast; ring
  have h_step_25255 : ((12 * (p * k) : ℕ) : ℤ) = (r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4 := by
    rw [h_step_2898]; push_cast; ring
  set lam : ℂ := (h_step_49829 : ℂ) with h_step_46293
  set aux_sym_8766 : ℂ := (aux_sym_829 : ℂ) with h_step_29428
  let Φ : ModularForm (Gamma p) ((12 * (p * k) : ℕ) : ℤ) :=
    ModularForm.mcast h_step_30533.symm (g₀.pow (12 * p)) +
      lam • ModularForm.mcast h_step_18222.symm (P.mul (aux_sym_2110 a + aux_sym_2110 b)) +
      (-(lam * aux_sym_8766)) • ModularForm.mcast h_step_25255.symm Q
  have h_step_17176 : ⇑Φ = ⇑g₀ ^ (12 * p) + lam • (⇑P * (⇑(aux_sym_2110 a) + ⇑(aux_sym_2110 b))) +
      (-(lam * aux_sym_8766)) • ⇑Q := by
    simp only [Int.natCast_mul, Nat.cast_ofNat, Int.natCast_add, _root_.neg_smul,
      FunLike.coe_add, ModularForm.coe_mcast, FunLike.coe_smul, ModularForm.coe_mul,
      FunLike.coe_neg, add_left_inj, Φ]
    exact ModularForm.coe_pow g₀ (12 * p)
  have h_step_20975 : ∀ γ : SL(2, ℤ), ⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
      (⇑g₀ ∣[(k : ℤ)] γ) ^ (12 * p) +
        lam • ((⇑P ∣[(r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4] γ) *
          (⇑(aux_sym_2110 (a ᵥ* (red γ).1)) + ⇑(aux_sym_2110 (b ᵥ* (red γ).1)))) +
        (-(lam * aux_sym_8766)) • (⇑Q ∣[(r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4] γ) := by
    intro γ
    have h1 : (⇑g₀ ^ (12 * p)) ∣[((12 * (p * k) : ℕ) : ℤ)] γ = (⇑g₀ ∣[(k : ℤ)] γ) ^ (12 * p) := by
      rw [h_step_30533]
      exact eq_of_complex_lem_722 _ _ _ _
    have h2 : (⇑P * (⇑(aux_sym_2110 a) + ⇑(aux_sym_2110 b))) ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
        (⇑P ∣[(r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4] γ) *
          (⇑(aux_sym_2110 (a ᵥ* (red γ).1)) + ⇑(aux_sym_2110 (b ᵥ* (red γ).1))) := by
      rw [h_step_18222, ModularForm.mul_slash_SL2, SlashAction.add_slash, h_step_51831 a γ ha, h_step_51831 b γ hb]
    have h3 : ⇑Q ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
        ⇑Q ∣[(r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4] γ := by
      rw [h_step_25255]
    rw [h_step_17176, SlashAction.add_slash, SlashAction.add_slash, ModularForm.SL_smul_slash,
      ModularForm.SL_smul_slash, h1, h2, h3]
  have hper : ∀ u, AnalyticAt ℂ (cuspFunction p ⇑(aux_sym_2110 u)) 0 := fun u =>
    ModularFormClass.analyticAt_cuspFunction_zero (aux_sym_2110 u) (by exact_mod_cast hp0) (by simp)
  have h_step_45708 : ∀ γ : SL(2, ℤ), qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ) =
      PowerSeries.mk (c' γ) ^ (12 * p) +
        lam • (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * aux_sym_2303) *
          (qExpansion p ⇑(aux_sym_2110 (a ᵥ* (red γ).1)) + qExpansion p ⇑(aux_sym_2110 (b ᵥ* (red γ).1)))) +
        (-(lam * aux_sym_8766)) • PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * aux_sym_9092) := by
    intro γ
    obtain ⟨h_step_16401, h_step_17067⟩ := h_step_239 γ
    obtain ⟨hPa, h_step_8840⟩ := h_step_54718 γ
    obtain ⟨hQa, hQq⟩ := h_step_43752 γ
    have aux_sym_5406 := complex_analytic_eq_lem_15 p _ h_step_16401 (12 * p - 1)
    rw [show 12 * p - 1 + 1 = 12 * p by omega] at aux_sym_5406
    have h_step_38690 := complex_analytic_lem_3 (hper (a ᵥ* (red γ).1)) (hper (b ᵥ* (red γ).1))
    have h_step_36498 := complex_analytic_lem_52 hPa h_step_38690
    rw [h_step_20975, qExpansion_add (complex_analytic_lem_3 aux_sym_5406.1
        (complex_analytic_lem_85 _ h_step_36498)) (complex_analytic_lem_85 _ hQa),
      qExpansion_add aux_sym_5406.1 (complex_analytic_lem_85 _ h_step_36498), qExpansion_smul h_step_36498,
      qExpansion_smul hQa, qExpansion_mul hPa h_step_38690, qExpansion_add (hper _) (hper _), aux_sym_5406.2, h_step_17067,
      h_step_8840, hQq]
  let R : Subring ℂ := B.map L.subtype
  have h_step_18731 : ∀ u : L, u ∈ B → (u : ℂ) ∈ R := fun u hu => ⟨u, hu, rfl⟩
  have hSC : ∀ z ∈ R, PowerSeries.C z ∈ (PowerSeries.map R.subtype).range := by
    intro z hz
    refine (aux_iff_lem_36 R _).mpr fun m => ?_
    rw [PowerSeries.coeff_C]
    split_ifs
    exacts [hz, R.zero_mem]
  have h_step_420 : ∀ T : PowerSeries ℤ,
      PowerSeries.map (Int.castRingHom ℂ) T ∈ (PowerSeries.map R.subtype).range := by
    intro T
    refine (aux_iff_lem_36 R _).mpr fun m => ?_
    rw [PowerSeries.coeff_map]
    simp
  have h_step_657 : ∀ γ m, c' γ m = ((∑ z, h_step_1902 ^ e z * aux_sym_9065 (red γ) m z : L) : ℂ) := by
    intro γ m
    push_cast
    simp only [c', aux_sym_10160]
    rfl
  have h_step_33915 : ∀ γ m, c' γ m ∈ R := fun γ m => by
    rw [h_step_657]
    exact h_step_18731 _ (B.sum_mem fun z _ => B.mul_mem (h_step_23433 _) (h_step_7592 _ _ _))
  have h_step_35311 : ∀ (u : Fin 2 → ZMod p) (i : ℕ), u ≠ 0 → (qExpansion p ⇑(aux_sym_2110 u)).coeff i ∈ R := by
    intro u i hu
    have h := h_step_18731 (((p : L) ^ 12)⁻¹ * ⟨_, h_step_29060 ⟨_, h_step_36129 u i hu⟩⟩)
      (B.mul_mem (h_step_2103 12) (h_step_27331 ⟨_, h_step_36129 u i hu⟩))
    convert h using 1
    push_cast
    field_simp
  have h_step_49895 : lam ∈ R := h_step_18731 _ h_step_25583
  have h_step_2664 : aux_sym_8766 ∈ R := h_step_18731 _ h_step_44300
  have hmem : ∀ γ : SL(2, ℤ), qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ) ∈
      (PowerSeries.map R.subtype).range := by
    intro γ
    rw [h_step_45708 γ, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    refine Subring.add_mem _ (Subring.add_mem _ (Subring.pow_mem _
      ((aux_iff_lem_36 R _).mpr fun m => by rw [PowerSeries.coeff_mk]; exact h_step_33915 γ m) _)
      (Subring.mul_mem _ (hSC _ h_step_49895) (Subring.mul_mem _ (h_step_420 _) (Subring.add_mem _
        ((aux_iff_lem_36 R _).mpr fun m => h_step_35311 _ m (h_step_4451 _ a ha))
        ((aux_iff_lem_36 R _).mpr fun m => h_step_35311 _ m (h_step_4451 _ b hb)))))) ?_
    exact Subring.mul_mem _ (hSC _ (R.neg_mem (R.mul_mem h_step_49895 h_step_2664))) (h_step_420 _)
  have h_step_36023 : ∀ (γ : SL(2, ℤ)) (i : ℕ), ∃ u : L,
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = u ∧ v u ≤ 1 := by
    intro γ i
    obtain ⟨u, hu, h_step_12282⟩ := Subring.mem_map.mp ((aux_iff_lem_36 R _).mp (hmem γ) i)
    exact ⟨u, h_step_12282.symm, hu⟩
  have h_step_52686 : ∀ γ, ∀ m < t, c' γ m = 0 := by
    intro γ m hm
    simp [c', hc3 (red γ) m _ hm]
  have hidx : 12 * p * t = p * r := by rw [aux_sym_8012, hrq]; ring
  have h_step_4847 : ∀ γ : SL(2, ℤ),
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff (p * r) =
        ((h_step_19017 (red γ) ^ (12 * p) + h_step_49829 * (constL (red γ) - aux_sym_829) : L) : ℂ) ∧
      ∀ i < p * r, (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = 0 := by
    intro γ
    obtain ⟨aux_sym_10106, aux_sym_8976⟩ := power_series_coeff_eq_zero_of_complex_lem_3 (c' γ) t (12 * p) (h_step_52686 γ)
    rw [hidx] at aux_sym_10106 aux_sym_8976
    have h_step_28781 : ((constL (red γ) : L) : ℂ) = (qExpansion p ⇑(aux_sym_2110 (a ᵥ* (red γ).1))).coeff 0 +
        (qExpansion p ⇑(aux_sym_2110 (b ᵥ* (red γ).1))).coeff 0 := by
      rw [h_step_45117 _ (h_step_4451 _ a ha), h_step_45117 _ (h_step_4451 _ b hb)]
      simp only [constL]
      split_ifs <;> push_cast <;> simp
    have h_step_35234 : aux_sym_2303.coeff 0 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h_step_38647]
    have h_step_40607 : aux_sym_9092.coeff 0 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h_step_48582]
    have h_step_18472 : c' γ t = ((h_step_19017 (red γ) : L) : ℂ) := h_step_657 γ t
    rw [h_step_45708 γ]
    simp only [map_mul, map_pow, PowerSeries.map_X, mul_assoc]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, aux_sym_10106,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl,
        ite_eq_left le_rfl,
        Nat.sub_self, power_series_complex_eq_lem_6, PowerSeries.coeff_map, map_add, h_step_35234, h_step_40607, ← h_step_28781,
        h_step_18472]
      simp only [map_one, Int.cast_one, smul_eq_mul, one_mul, mul_one]
      rw [h_step_46293, h_step_29428]
      push_cast
      ring
    · rw [map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, aux_sym_8976 i hi,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hi),
        ite_eq_right (not_le.mpr hi)]
      ring
  have h_step_8471 : ∀ γ : SL(2, ℤ), ∃ (r' : ℕ) (u : L), v u = 1 ∧
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff r' = u ∧
      ∀ i < r', (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = 0 := fun γ =>
    ⟨p * r, _, aux_sym_6910 (red γ), (h_step_4847 γ).1, (h_step_4847 γ).2⟩
  have hθ : aux_sym_4133 κ s τ =
      (fun y : Fin 3 → ZMod p => aux_sym_5297 κ τ y * ModularForm.eta τ ^ s) := rfl
  have hf1 : f 1 τ = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    have h0 := congrFun aux_sym_6647 z
    rw [Finset.sum_apply] at h0
    have h2 : red 1 = 1 := map_one _
    have : ∑ h ∈ S, aux_sym_9481 ρ (h * red 1) (aux_sym_4133 κ s τ) z = 0 := by
      simp only [h2, mul_one, hθ, eq_of_zmod_complex_lem_10]
      rw [← Finset.sum_mul, h0, Pi.zero_apply, zero_mul]
    rw [this, mul_zero]
  have hg0 : g₀ τ = 0 := by rw [hg₀]; exact hf1
  have h_step_33343 : φ j ≠ 0 := fun h => h_step_34028 (by ext; simp [aux_sym_3518, h])
  have h_step_2030 : aux_sym_8766 * ModularForm.E₄ τ ^ (3 * (p - 1)) =
      φ x * ModularForm.discriminant τ ^ (p - 1) := by
    have hs : aux_sym_8766 = φ x / φ j ^ (p - 1) := by simp [aux_sym_8766, aux_sym_829, aux_sym_2846, aux_sym_3518]
    rw [hs, pow_mul, ← hj, mul_pow]
    field_simp
  have h_step_35331 : Φ τ = 0 := by
    have h := congrFun h_step_17176 τ
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul] at h
    rw [h, hg0, h_step_4562, h_step_18299, h_step_8214 a τ ha, h_step_8214 b τ hb, zero_pow (by positivity), pow_add]
    linear_combination
      (-lam * ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ (3 * m')) * h_step_2030 +
        (-lam * ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ (3 * m') *
          ModularForm.discriminant τ ^ (p - 1)) * hx
  have hΔ : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  set μ : ℂ := (ModularForm.discriminant τ)⁻¹ ^ ((12 : ℕ) : ℂ)⁻¹ with hμ
  have h_step_2657 : μ ^ 12 = (ModularForm.discriminant τ)⁻¹ := Complex.cpow_nat_inv_pow _ (by norm_num)
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at h_step_2657
    exact (inv_ne_zero hΔ) h_step_2657.symm
  have hjc : (aux_sym_3518 : ℂ) = μ ^ 12 * ModularForm.E₄ τ ^ 3 := by
    rw [h_step_2657, ← hj]
    change φ j = _
    field_simp
  have hDL : ((1 : L) : ℂ) = μ ^ 12 * ModularForm.discriminant τ := by
    rw [h_step_2657, inv_mul_cancel₀ hΔ]
    simp
  exact (hInt p (p * k) Φ L v τ μ aux_sym_3518 1 hp1.le aux_sym_6589 hμ0 hjc hDL h_step_36023).2
    (by rw [AbsoluteValue.map_one]; exact h_step_20349) h_step_8471 h_step_35331

end AuxNs3019
