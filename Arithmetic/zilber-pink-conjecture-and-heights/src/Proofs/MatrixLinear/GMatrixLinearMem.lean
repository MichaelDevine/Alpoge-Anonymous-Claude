import Proofs.MatrixLinear.GSubmoduleMem328
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.G
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def IsMatrixLinearMemPred30 {G : Type} [Group G] (σ σ' : G →* IsMultiplicativeSpectrumPoint g) (A : Set G) (y : PlacedSiteTensor g ℤ) : Set (PlacedSiteTensor g ℤ) :=
  (fun γ => complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹) '' (Submonoid.closure A : Set G)
theorem matrix_linear_mem_lem_1312 {G : Type} [Group G] {σ σ' : G →* IsMultiplicativeSpectrumPoint g} {A : Set G} {y : PlacedSiteTensor g ℤ} {γ : G}
    (h : γ ∈ Submonoid.closure A) : ∀ z ∈ IsMatrixLinearMemPred30 σ σ' A y, complexAnalyticDef_70 (σ γ) * z * complexAnalyticDef_70 (σ' γ)⁻¹ ∈ IsMatrixLinearMemPred30 σ σ' A y := by
  rintro _ ⟨δ, hδ, rfl⟩
  refine ⟨γ * δ, mul_mem h hδ, ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, core_arithmetic_eq_lem_994, mul_assoc]
theorem matrix_linear_le_lem_1484 {G : Type} [Group G] {σ σ' : G →* IsMultiplicativeSpectrumPoint g} {A : Set G} {y : PlacedSiteTensor g ℤ} : y ∈ IsMatrixLinearMemPred30 σ σ' A y :=
  ⟨1, one_mem _, by simp [core_arithmetic_eq_lem_13604]⟩
theorem matrix_linear_exists_lem_1464 {B : ℝ} (hB : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (by linarith) (by omega)

theorem core_arithmetic_le_lem_14 (artin_galois_le_of_submodule_sum_lem : IsLinIndepExistsPred20) (cg : IsLinIndepExistsPred6) (g : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* IsMultiplicativeSpectrumPoint g) (A : Set G)
    (y : PlacedSiteTensor g ℤ) (B : ℝ) (𝔥 : Lie g) τ N v, 2 ≤ B → AbelianHeightsNs314 B y → PolynomialRingsNs1658 σ A B → PolynomialRingsNs1658 σ' A B → ArtinGaloisNs1668 𝔥 τ → MatrixLinearNs80 𝔥 N v →
    (N : ℝ) ≤ B → Stab (complexAnalyticDef_62 (artinGaloisDef_132 τ) (artinGaloisDef_132 τ)) (IsMatrixLinearMemPred30 σ σ' A y) → (∀ z ∈ submoduleDef_294 (IsMatrixLinearMemPred30 σ σ' A y), z * submoduleDef_244 v = submoduleDef_244 v * z) ∨
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ IsMatrixLinearMemPred30 σ σ' A y, CoreArithmeticNs1746 l (z * v - v * z)) → l ∣ m := by
  obtain ⟨c₁, artin_galois_le_of_submodule_sum_lem⟩ := artin_galois_le_of_submodule_sum_lem g
  obtain ⟨c₂, cg⟩ := cg g
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G _ σ σ' A y B 𝔥 τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := artin_galois_le_of_submodule_sum_lem G σ σ' A y B hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  have sub : (Set.range fun i => complexAnalyticDef_70 (σ (w i)) * y * complexAnalyticDef_70 (σ' (w i))⁻¹) ⊆ IsMatrixLinearMemPred30 σ σ' A y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  have e : submoduleDef_294 (Set.range fun i => complexAnalyticDef_70 (σ (w i)) * y * complexAnalyticDef_70 (σ' (w i))⁻¹) = submoduleDef_294 (IsMatrixLinearMemPred30 σ σ' A y) :=
    le_antisymm (Submodule.span_mono (Set.image_mono sub))
      (matrix_linear_mem_of_submodule_lem_68 LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))
  have := cg 𝔥 τ N v n _ (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (matrix_linear_exists_lem_1464 hB _)) (hN.trans (matrix_linear_exists_lem_1464 hB _))
    (fun i => artin_galois_le_lem_50 (b c₁ _ (hw i)).1 (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li
    (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩

theorem matrix_linear_eq_lem_10162 (γ : IsMultiplicativeSpectrumPoint g) (x : AbelianHeightsNs14 g ℝ) : complexAnalyticDef_68 (complexAnalyticDef_136 ℝ γ x) = submoduleDef_244 (complexAnalyticDef_70 γ) * complexAnalyticDef_68 x * submoduleDef_244 (complexAnalyticDef_70 γ⁻¹) := by
  rw [core_arithmetic_eq_lem_17066, mul_assoc, core_arithmetic_eq_lem_16228, mul_one]
theorem matrix_linear_eq_lem_2922 {x : AbelianHeightsNs14 g ℤ} (h : PolynomialRingsNs660 x) : PolynomialRingsNs660 (x.map (Int.cast : ℤ → ℝ)) := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix h
  have matrix_eq_zero_lem_168 : (Int.castRingHom ℝ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [map_add, map_mul, map_mul, matrix_eq_zero_lem_168, map_zero] at h
  exact h
theorem matrix_linear_eq_lem_9978 {G : Type} [Group G] (σ : G →* IsMultiplicativeSpectrumPoint g) (γ T : G) :
    complexAnalyticDef_70 (σ γ) * complexAnalyticDef_68 ((σ T).1 - 1) * complexAnalyticDef_70 (σ γ)⁻¹ = complexAnalyticDef_68 ((σ (γ * T * γ⁻¹)).1 - 1) := by
  rw [core_arithmetic_eq_lem_7434, mul_sub, sub_mul, mul_one, core_arithmetic_eq_lem_19022, map_mul, map_mul, map_inv]; rfl
theorem matrix_linear_eq_lem_72 (γ : IsMultiplicativeSpectrumPoint g) : (γ.1 - 1).map (Int.cast : ℤ → ℝ) = complexAnalyticDef_30 ℝ γ - 1 := by
  have := map_sub (Int.castRingHom ℝ).mapMatrix γ.1 1
  rw [map_one] at this; exact this

theorem matrix_linear_eq_lem_20 : IsMatrixLinearEqPred1678 := fun l1 _ artin_galois_le_of_submodule_sum_lem matrix_linear_le_lem_2088 cg g => by
  obtain ⟨c, rr⟩ := core_arithmetic_le_lem_14 artin_galois_le_of_submodule_sum_lem cg g
  obtain ⟨_, -, matrix_linear_le_lem_2088⟩ := matrix_linear_le_lem_2088 g
  refine ⟨c, fun G _ ρ 𝒯 A B T 𝔥 N v F gen hB sh hT h1 h2 h3 s hs hn hp hN => ?_⟩
  have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
  set Λ := IsMatrixLinearMemPred30 (ρ false) (ρ false) A (complexAnalyticDef_68 ((ρ false T).1 - 1))
  have hU : ∀ γ, ∀ x ∈ (submoduleDef_294 Λ).comap (matrixDef_478 ℝ), complexAnalyticDef_136 ℝ (ρ false γ) x ∈ (submoduleDef_294 Λ).comap (matrixDef_478 ℝ) := fun γ x hx => by
    change complexAnalyticDef_68 (_ : AbelianHeightsNs14 g ℝ) ∈ submoduleDef_294 Λ
    rw [matrix_linear_eq_lem_10162]; exact matrix_linear_mem_lem_2478 (matrix_linear_mem_lem_1312 (top γ)) _ hx
  refine (rr G _ _ A _ B 𝔥 _ N v hB hT sh sh hn hp hN (matrix_linear_mem_of_submodule_lem_68 _ _ fun z hz => ?_)).imp
    (fun h => ⟨_, matrix_linear_eq_lem_2922 h3, fun γ => ?_, fun e => h1 ?_⟩) fun ⟨m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ => ⟨m, m1, log_sum_prod_exists_lem, fun l hl => abelian_heights_eq_lem_2914 l ?_⟩
  · obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := F.split false
    have m := submodule_mem_lem_328 hz
    obtain ⟨γ, -, rfl⟩ := hz
    simp only [matrix_linear_eq_lem_9978, core_arithmetic_eq_lem_24410, matrix_linear_eq_lem_72] at m ⊢
    have := matrix_linear_ne_zero_lem_38 _ hU s hs _ m
    have e := matrix_linear_mem_lem_1776 (γ * T * γ⁻¹)
    have e' := core_arithmetic_eq_lem_11396 (R := ℝ) (ρ false (γ * T * γ⁻¹))
    rw [core_arithmetic_eq_lem_20202, ← core_arithmetic_eq_lem_5070]
    change complexAnalyticDef_68 (_ : AbelianHeightsNs14 g ℝ) ∈ submoduleDef_294 Λ at this
    convert this using 2
    unfold complexAnalyticDef_136 at e
    generalize complexAnalyticDef_30 ℝ (ρ false (γ * T * γ⁻¹))⁻¹ = b at *
    generalize complexAnalyticDef_30 ℝ (ρ false (γ * T * γ⁻¹)) = a at *
    linear_combination (norm := noncomm_ring) a * Z * e' - e * a
  · refine (matrix_linear_le_lem_2088 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ (hU γ _ ?_)))
    change complexAnalyticDef_68 (_ : AbelianHeightsNs14 g ℝ) ∈ submoduleDef_294 Λ
    rw [← core_arithmetic_eq_lem_24410]; exact submodule_mem_lem_328 matrix_linear_le_lem_1484
  · have a3 := ((l1 g).1 _ hn.1).2.2.1
    have k := matrix_linear_eq_lem_2922 h3
    have h2' := congrArg (Int.castRingHom ℝ).mapMatrix h2
    rw [map_mul, map_zero] at h2'
    have h0 : ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = 0 := by
      change Matrix.map _ (Int.cast : ℤ → ℝ) * Matrix.map _ (Int.cast : ℤ → ℝ) = 0 at h2'
      generalize ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = x at *
      by_contra h0
      have := matrix_linear_lt_of_matrix_lem_10 a3 PosDef.one (y := xᵀ) (by rwa [Ne, transpose_eq_zero])
      have z : xᵀ * matrixMatrixDef_250 (s false) * xᵀᵀ * 1 = 0 := by
        unfold PolynomialRingsNs660 at k
        rw [transpose_transpose, matrixMatrixDef_250]
        linear_combination (norm := noncomm_ring) J (Fin g) ℝ * e * x + J (Fin g) ℝ * artinGaloisDef_132 (s false) * h2'
          - k * artinGaloisDef_132 (s false) * x
      rw [z] at this; simp at this
    refine Subtype.ext (sub_eq_zero.1 ?_)
    ext i j
    exact Int.cast_eq_zero.1 (congrFun (congrFun h0 i) j)
  · rintro _ ⟨γ, -, rfl⟩
    simpa only [matrix_linear_eq_lem_9978] using hl γ

def matrixLinearDef_426 (l : ℕ) (v : PlacedSiteTensor g ℤ) : Subgroup (IsMultiplicativeSpectrumPoint g) where
  carrier := {δ | CoreArithmeticNs1746 l (complexAnalyticDef_70 δ * v - v * complexAnalyticDef_70 δ)}
  one_mem' := fun a b => by simp [core_arithmetic_eq_lem_13604]
  mul_mem' {a b} ha hb := by
    change CoreArithmeticNs1746 l _
    convert matrix_eq_lem_1552 (matrix_eq_lem_2762 (complexAnalyticDef_70 a) hb) (matrix_eq_lem_998 ha (complexAnalyticDef_70 b)) using 1
    rw [core_arithmetic_eq_lem_994]; noncomm_ring
  inv_mem' {a} ha := by
    change CoreArithmeticNs1746 l _
    convert core_arithmetic_eq_of_matrix_lem_830 (matrix_eq_lem_998 (matrix_eq_lem_2762 (complexAnalyticDef_70 a⁻¹) ha) (complexAnalyticDef_70 a⁻¹)) using 1
    linear_combination (norm := noncomm_ring) core_arithmetic_eq_lem_3142 a * v * complexAnalyticDef_70 a⁻¹ - complexAnalyticDef_70 a⁻¹ * v * core_arithmetic_eq_lem_20484 a

section
variable {G : Type} [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) (A : Set G)
def IsAbsExistsPred358 : Set (IsMultiplicativeSpectrumPoint g × IsMultiplicativeSpectrumPoint g) := {p | ∃ j, ∃ a ∈ A, (ρ j a, ρ false a) = p}
def IsMatrixLinearMemPred80 : Set (PlacedSiteTensor g ℤ) := IsMatrixLinearMemPred30 (MonoidHom.fst (IsMultiplicativeSpectrumPoint g) (IsMultiplicativeSpectrumPoint g)) (MonoidHom.snd _ _) (IsAbsExistsPred358 ρ A) 1
variable {ρ A}
theorem matrix_linear_mem_lem_2184 (gen : Submonoid.closure A = ⊤) (j : Bool) (γ : G) :
    ∀ y ∈ IsMatrixLinearMemPred80 ρ A, complexAnalyticDef_70 (ρ j γ) * y * complexAnalyticDef_70 (ρ false γ)⁻¹ ∈ IsMatrixLinearMemPred80 ρ A := by
  have : Submonoid.closure A ≤ (Submonoid.closure (IsAbsExistsPred358 ρ A)).comap ((ρ j).prod (ρ false)) :=
    Submonoid.closure_le.2 fun a ha => Submonoid.subset_closure ⟨j, a, ha, rfl⟩
  have h : (ρ j γ, ρ false γ) ∈ Submonoid.closure (IsAbsExistsPred358 ρ A) := this (gen ▸ Submonoid.mem_top γ)
  have := matrix_linear_mem_lem_1312 (σ := MonoidHom.fst (IsMultiplicativeSpectrumPoint g) (IsMultiplicativeSpectrumPoint g)) (σ' := MonoidHom.snd _ _) (y := 1) h
  simp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at this
  exact this
theorem matrix_linear_mem_lem_544 {P : PlacedSiteTensor g ℤ → Prop} (h1 : P 1)
    (h : ∀ j a, ∀ y ∈ IsMatrixLinearMemPred80 ρ A, P y → P (complexAnalyticDef_70 (ρ j a) * y * complexAnalyticDef_70 (ρ false a)⁻¹)) : ∀ y ∈ IsMatrixLinearMemPred80 ρ A, P y := by
  rintro _ ⟨p, hp, rfl⟩
  induction hp using Submonoid.closure_induction_left with
  | one => simpa only [map_one, inv_one, core_arithmetic_eq_lem_13604, mul_one] using h1
  | mul_left x hx p hp ih =>
    obtain ⟨j, a, -, rfl⟩ := hx
    have := h j a _ ⟨p, hp, rfl⟩ ih
    simp only [MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, core_arithmetic_eq_lem_994,
      mul_assoc] at this ⊢
    exact this
theorem matrix_linear_mem_lem_1950 {l : ℕ} {v v' : PlacedSiteTensor g ℤ}
    (hl : ∀ γ, CoreArithmeticNs1746 l (complexAnalyticDef_70 (ρ true γ * (ρ false γ)⁻¹) * v - v' * complexAnalyticDef_70 (ρ true γ * (ρ false γ)⁻¹))) :
    ∀ y ∈ IsMatrixLinearMemPred80 ρ A, CoreArithmeticNs1746 l (y * v - v * y) := by
  have h1 := hl 1
  simp only [map_one, inv_one, mul_one, core_arithmetic_eq_lem_13604, one_mul] at h1
  have d : ∀ j γ, ρ j γ * (ρ false γ)⁻¹ ∈ matrixLinearDef_426 l v := by
    rintro (_ | _) γ
    · rw [mul_inv_cancel]; exact one_mem _
    · have := abelian_heights_eq_lem_1484 (hl γ) (matrix_eq_lem_998 h1 (complexAnalyticDef_70 (ρ true γ * (ρ false γ)⁻¹)))
      rw [sub_mul, sub_sub, add_sub_cancel] at this
      exact this
  have k := matrix_linear_mem_lem_544 (ρ := ρ) (A := A) (P := fun y => ∃ δ, y = complexAnalyticDef_70 δ ∧ ∀ α, ρ false α * δ * (ρ false α)⁻¹ ∈ matrixLinearDef_426 l v)
    ⟨1, core_arithmetic_eq_lem_13604.symm, fun α => by rw [mul_one, mul_inv_cancel]; exact one_mem _⟩ (by
      rintro j a _ - ⟨δ, rfl, ih⟩
      refine ⟨ρ j a * δ * (ρ false a)⁻¹, by rw [core_arithmetic_eq_lem_994, core_arithmetic_eq_lem_994], fun α => ?_⟩
      have e : ρ false α * (ρ j a * δ * (ρ false a)⁻¹) * (ρ false α)⁻¹ = (ρ j α * (ρ false α)⁻¹)⁻¹ *
          (ρ j (α * a) * (ρ false (α * a))⁻¹) * (ρ false (α * a) * δ * (ρ false (α * a))⁻¹) := by
        simp only [map_mul]; group
      rw [e]
      exact mul_mem (mul_mem (inv_mem (d j α)) (d j (α * a))) (ih (α * a)))
  intro y hy
  obtain ⟨δ, rfl, h⟩ := k y hy
  have := h 1
  rw [map_one, inv_one, mul_one, one_mul] at this
  exact this
end

theorem matrixDef_4 : IsMatrixLinearEqPred698 := fun l1 _ artin_galois_le_of_submodule_sum_lem matrix_linear_le_lem_2088 cg linear_recurrence_eq_zero_of_submodule_matrix_lem_4 g => by
  obtain ⟨c, rr⟩ := core_arithmetic_le_lem_14 artin_galois_le_of_submodule_sum_lem cg g
  obtain ⟨_, -, matrix_linear_le_lem_2088⟩ := matrix_linear_le_lem_2088 g
  refine ⟨c, fun G _ ρ 𝒯 A B b 𝔥 N v F gen hB sh hb s hs hn hp hN ne => ?_⟩
  have st := matrix_linear_mem_lem_2184 (ρ := ρ) gen
  have artin_galois_le_lem_2234 : Stab (complexAnalyticDef_62 (artinGaloisDef_132 b) (artinGaloisDef_132 b)) (IsMatrixLinearMemPred80 ρ A) := matrix_linear_mem_of_submodule_lem_68 _ _ (matrix_linear_mem_lem_544
    (by rw [matrix_eq_lem_2916, core_arithmetic_eq_lem_20202, mul_one, one_mul, sub_self]; exact zero_mem _)
    fun j a y hy ih => ((linear_recurrence_eq_zero_of_submodule_matrix_lem_4 g).2 G ρ 𝒯 F).2 false j _ (st j) _ hb y hy ih a)
  have matrixLinearDef_1370 : Stab (complexAnalyticDef_62 (artinGaloisDef_132 (s false)) (artinGaloisDef_132 (s false))) (IsMatrixLinearMemPred80 ρ A) := fun y hy => by
    have := add_mem (F.key false false _ (st false) s hs _ hb y hy) (artin_galois_le_lem_2234 y hy)
    rwa [core_arithmetic_eq_zero_lem_842, LinearMap.sub_apply, sub_add_cancel] at this
  have s1 : PolynomialRingsNs1658 (MonoidHom.fst (IsMultiplicativeSpectrumPoint g) (IsMultiplicativeSpectrumPoint g)) (IsAbsExistsPred358 ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_fst] using sh j a ha
  have s2 : PolynomialRingsNs1658 (MonoidHom.snd (IsMultiplicativeSpectrumPoint g) (IsMultiplicativeSpectrumPoint g)) (IsAbsExistsPred358 ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_snd] using sh false a ha
  refine (rr _ _ _ _ 1 B 𝔥 _ N v hB (artin_galois_le_lem_50 matrix_lt_lem_32 (by linarith)) s1 s2 hn hp hN matrixLinearDef_1370).imp
    (fun h => ⟨artinGaloisDef_132 (s true) - artinGaloisDef_132 (s false), core_arithmetic_eq_lem_6976 ((l1 g).1 _ (F.mem s hs _)).2.1 ((l1 g).1 _ hn.1).2.1,
      fun γ => ?_, fun e => ne (matrix_linear_eq_lem_4674 l1 (F.mem s hs _) hn.1 ?_)⟩)
    fun ⟨m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ => ⟨m, m1, log_sum_prod_exists_lem, fun l v' hl => abelian_heights_eq_lem_2914 l (matrix_linear_mem_lem_1950 hl)⟩
  · refine (matrix_linear_le_lem_2088 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ ?_))
    rw [matrix_linear_eq_lem_10162]
    refine matrix_linear_mem_lem_2478 (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (submodule_mem_lem_328 matrix_linear_le_lem_1484)
    rwa [matrix_eq_lem_2916, core_arithmetic_eq_lem_20202, mul_one, one_mul, ← core_arithmetic_eq_lem_17614, sub_sub_sub_cancel_right] at this
  · linear_combination (norm := noncomm_ring) e

end MatrixLinearNs2372.ComplexAnalyticNs108.G
