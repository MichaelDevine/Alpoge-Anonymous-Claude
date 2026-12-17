module
public import Proofs.MvPolynomial.MvpolyMatrixDet12

public section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open aux_sym_5167.AuxNs256 TensorProduct AuxNs60

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : AuxNs4083 R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

private theorem submodule_le_lem_19 {ι : Type} (y : ι → K) (m : ℕ) :
    aux_sym_2433 B y m ≤ Submodule.span B (Set.range fun γ : Fin m → ι => aux_sym_4545 y γ) := by
  induction m with
  | zero =>
    rw [aux_sym_2433, pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨Fin.elim0, by simp [aux_sym_4545]⟩
  | succ m ih =>
    rw [aux_sym_2433, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.snoc β a, by simp [aux_sym_4545, Fin.prod_univ_castSucc]⟩

private theorem submodule_mem_lem_13 {ι : Type} (y : ι → K) (m : ℕ) (p : aux_sym_2433 B y m) :
    p ∈ Submodule.span B (Set.range fun γ : Fin m → ι =>
      (⟨aux_sym_4545 y γ, aux_sym_4486 B y γ⟩ : aux_sym_2433 B y m)) := by
  have key := submodule_le_lem_19 y m p.2
  rw [show (Set.range fun γ : Fin m → ι => aux_sym_4545 y γ) = (aux_sym_2433 B y m).subtype ''
    Set.range fun γ : Fin m → ι => (⟨aux_sym_4545 y γ, aux_sym_4486 B y γ⟩ : aux_sym_2433 B y m)
    by rw [← Set.range_comp]; rfl, ← Submodule.map_span] at key
  obtain ⟨q, hq, hqp⟩ := key
  rwa [← Subtype.ext hqp]

omit [Algebra R B] in
private theorem aux_eq_lem_12595 {𝒟 : auxDef_12311 F B T} (φ : 𝒟.AuxStruct202 𝒟) (r : T)
    (z : T ⊗[B] aux_sym_2624 B F.coord) : φ.onFun (r • z) = φ.aux_sym_9295 r • φ.onFun z := by
  rw [Algebra.smul_def, map_mul, φ.alg_hom_fld_15, ← Algebra.smul_def]

omit [Algebra R B] in
private theorem aux_eq_lem_1075 {𝒟 : auxDef_12311 F B T} {t : Tˣ} {φ : 𝒟.AuxStruct202 𝒟}
    (hφ : matrixDef_33 t φ) (a : F.fld_219) :
    φ.onFun (auxDef_3034 F B T a) = auxDef_3034 F B T a := by
  have h := hφ.1 0 1 (auxDef_6989 B F.aux_sym_9665 F.origin a)
    (by simp [auxDef_6989, map_div₀, F.fld_817])
  simpa [auxDef_3034, auxDef_4159] using h

private theorem eq_of_alg_hom_lem_27 [IsScalarTower R B K] {𝒟 : auxDef_12311 F B T} {t : Tˣ}
    {φ : 𝒟.AuxStruct202 𝒟} (hφ : matrixDef_33 t φ)
    (hR : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      φ.aux_sym_9295 (algebraMap B T (algebraMap R B r)) =
        (t : T) ^ d * algebraMap B T (algebraMap R B r))
    (π : AuxNs4935 F B) (l : F.AuxNs781) (s : T ⊗[B] aux_sym_2433 B F.coord (F.order + 2)) :
    ∃ s', φ.onFun (auxDef_11666 F B T _ s) = auxDef_11666 F B T _ s' ∧
      φ.aux_sym_9295 (linearMapDef_110 B T (π.form l) s) =
        (t : T) ^ F.aux_sym_4039 * linearMapDef_110 B T (π.form l) s' := by
  induction s using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ =>
    obtain ⟨s₁', e₁, f₁⟩ := h₁
    obtain ⟨s₂', e₂, f₂⟩ := h₂
    exact ⟨s₁' + s₂', by rw [map_add, map_add, e₁, e₂, map_add],
      by rw [map_add, map_add, f₁, f₂, map_add, mul_add]⟩
  | tmul r p =>
    refine Submodule.span_induction (p := fun p _ => ∀ r : T, ∃ s',
      φ.onFun (auxDef_11666 F B T _ (r ⊗ₜ p)) = auxDef_11666 F B T _ s' ∧
      φ.aux_sym_9295 (linearMapDef_110 B T (π.form l) (r ⊗ₜ p)) =
        (t : T) ^ F.aux_sym_4039 * linearMapDef_110 B T (π.form l) s') ?_ ?_ ?_ ?_
      (submodule_mem_lem_13 F.coord _ p) r
    · rintro _ ⟨γ, rfl⟩ r
      refine ⟨φ.aux_sym_9295 r ⊗ₜ ⟨aux_sym_4545 F.coord γ, aux_sym_4486 B F.coord γ⟩, ?_,
        ?_⟩
      · have h := hφ.1 0 r (linearMapDef_50 B F.coord F.origin _
          ⟨aux_sym_4545 F.coord γ, aux_sym_4486 B F.coord γ⟩)
          (by simp [linearMapDef_50, aux_sym_4545, map_div₀, map_prod, F.fld_817])
        simpa using h
      · simp only [linearMapDef_110, LinearMap.comp_apply, LinearMap.baseChange_tmul,
          LinearEquiv.coe_coe, AlgebraTensorModule.rid_tmul, π.fld_1752, Algebra.smul_def,
          map_mul, hR _ _ (F.fld_381 l γ)]
        ring
    · intro r
      exact ⟨0, by simp⟩
    · intro p q _ _ hp hq r
      obtain ⟨p', e₁, f₁⟩ := hp r
      obtain ⟨q', e₂, f₂⟩ := hq r
      exact ⟨p' + q', by rw [tmul_add, map_add, map_add, e₁, e₂, map_add],
        by rw [tmul_add, map_add, map_add, f₁, f₂, map_add, mul_add]⟩
    · intro b p _ hp r
      rw [← smul_tmul]
      exact hp _

private theorem aux_eq_lem_4004 {π : AuxNs4935 F B} {𝒟 : auxDef_12311 F B T} (hs : π.AuxNs1447 𝒟)
    (hg : auxDef_7052 F B T) {z : T ⊗[B] aux_sym_2624 B F.coord} (hz : z ∈ 𝒟.aux_decl_58 (F.order + 2)) :
    ∃ s, auxDef_11666 F B T (F.order + 2) s = z := by
  refine LinearMap.mem_range.1 (((hg.2.2.2.2 _ (Nat.le_add_right _ 2)).2 z).1 fun c => ?_)
  have h := hz c
  rwa [hs.2.2.2.1, hs.2.2.2.2.1] at h

theorem aux_lem_4854 : auxDef_8656 := by
  intro hL R K _ _ _ g F B T _ _ _ _ _ _ π 𝒟 μ t φ hg h_step_52168 hs hμ hR hφ
  obtain ⟨f, hf⟩ : ∃ f : ℤ, f = F.fld_1433 + (g - 1 : ℤ) * F.fld_2171 := ⟨_, rfl⟩
  obtain ⟨aux_sym_5355, h_step_23904⟩ : ∃ aux_sym_5355 : ℕ, aux_sym_5355 = F.fld_1433 + g * F.fld_2171 := ⟨_, rfl⟩
  refine ⟨⟨fun β => ?_, fun x ω => ?_⟩, ?_⟩
  · rw [hμ.1 β, one_smul, map_prod]
    exact Finset.prod_congr rfl fun i _ => aux_eq_lem_1075 hφ (β i)
  · obtain ⟨E, j, l⟩ := x
    have hu : IsUnit (algebraMap B T (π.fld_1200.minor π.base)) := π.fld_1266.map _
    have h_step_19501 : ∀ E', φ.aux_sym_9295 (algebraMap B T (π.fld_1200.minor E')) =
        ((t ^ (aux_sym_5355 : ℤ) : Tˣ) : T) * algebraMap B T (π.fld_1200.minor E') := fun E' => by
      rw [π.aux_sym_4906, hR aux_sym_5355 _ (h_step_23904 ▸ (hL R K g F B π).1 E'), zpow_natCast,
        Units.val_pow_eq_pow_val]
    have h_step_27571 : ∀ i, φ.onFun ((ω : Fin g → T ⊗[B] aux_sym_2624 B F.coord) i) =
        ((t ^ auxDef_13243 F i : Tˣ) : T) • (φ.push ω : Fin g → T ⊗[B] aux_sym_2624 B F.coord) i := by
      intro i
      simp only [aux_sym_2482.AuxStruct202.push, hφ.2, Matrix.diagonal_apply, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_smul, ← Units.val_mul, ← zpow_add,
        add_neg_cancel, zpow_zero, Units.val_one, one_smul]
    have h_step_12338 : ∀ i, φ.aux_sym_9295 (algebraMap B T (π.aux_decl_4 E j i)) •
        φ.onFun ((ω : Fin g → T ⊗[B] aux_sym_2624 B F.coord) i) = ((t ^ ((aux_sym_5355 : ℤ) + f) : Tˣ) : T) •
          (algebraMap B T (π.aux_decl_4 E j i) • (φ.push ω : Fin g → T ⊗[B] aux_sym_2624 B F.coord) i) := by
      intro i
      rw [h_step_27571, smul_smul, smul_smul]
      congr 1
      simp only [AuxNs4935.aux_decl_4, AuxNs4935.aux_sym_257, auxDef_9852, auxDef_13243]
      split_ifs <;> simp only [map_mul, mul_one, h_step_19501]
      · rw [← hf, zpow_add, Units.val_mul]
        ring
      · rw [show (aux_sym_5355 : ℤ) + f = aux_sym_5355 + aux_sym_5355 + -F.fld_2171 by rw [hf, h_step_23904]; push_cast; ring,
          zpow_add, zpow_add, Units.val_mul, Units.val_mul]
        ring
    obtain ⟨s, hs₀⟩ := aux_eq_lem_4004 hs h_step_52168 (Submodule.smul_mem _ (↑hu.unit⁻¹ : T)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (algebraMap B T (π.aux_decl_4 E j i))
        (ω.2 i trivial)))
    have h_step_46620 : algebraMap B T (π.fld_1200.minor π.base) • auxDef_11666 F B T _ s =
        ∑ i, algebraMap B T (π.aux_decl_4 E j i) • (ω : Fin g → T ⊗[B] aux_sym_2624 B F.coord) i := by
      rw [hs₀, smul_smul, IsUnit.mul_val_inv, one_smul]
    obtain ⟨s', h_step_1901, h_step_35644⟩ := eq_of_alg_hom_lem_27 hφ hR π l s
    have h₁ := congrArg φ.onFun h_step_46620
    rw [aux_eq_lem_12595, h_step_1901, h_step_19501, map_sum] at h₁
    simp only [aux_eq_lem_12595, h_step_12338, ← Finset.smul_sum] at h₁
    have h_step_38915 : algebraMap B T (π.fld_1200.minor π.base) •
        auxDef_11666 F B T _ (((t ^ (-f) : Tˣ) : T) • s') =
          ∑ i, algebraMap B T (π.aux_decl_4 E j i) • (φ.push ω : Fin g → T ⊗[B] aux_sym_2624 B F.coord) i := by
      calc _ = ((t ^ (-((aux_sym_5355 : ℤ) + f)) : Tˣ) : T) • ((((t ^ (aux_sym_5355 : ℤ) : Tˣ) : T) *
            algebraMap B T (π.fld_1200.minor π.base)) • auxDef_11666 F B T _ s') := by
            rw [map_smul, smul_smul, smul_smul, ← mul_assoc, ← Units.val_mul, ← zpow_add,
              show -((aux_sym_5355 : ℤ) + f) + aux_sym_5355 = -f by ring, mul_comm]
        _ = _ := by
            rw [h₁, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
              Units.val_one, one_smul]
    rw [hμ.2 E j l ω s h_step_46620, hμ.2 E j l (φ.push ω) _ h_step_38915, h_step_35644, map_smul, smul_eq_mul,
      ← mul_assoc, ← Units.val_mul, ← zpow_add]
    congr 1
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hf]
    congr 2
    ring
  · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [hφ.2, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp only [auxDef_13243, Fin.val_zero, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte,
      neg_neg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 2
    push_cast
    ring

end aux_sym_5167.aux_sym_6953.AuxNs1443
