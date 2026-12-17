import Proofs.NumberField.NumberFieldMvpolyPolyDefs3
import Proofs.Complex.SubgroupComplexCardEq
import Proofs.NumberField.NumberFieldMatrixRingHom6
import Proofs.MvPolynomial.MvpolyRingHomSubfieldEq

namespace AuxNs4304.AuxNs108

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField Height Module AuxNs3983 AuxNs98 aux_sym_5167.aux_sym_6953.AuxNs108
open scoped Polynomial AlgebraicGeometry

namespace IntermediateFieldNumberFieldNs5

section Kernel
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : AuxNs3983 g k Γ)

def kernel (n : ℕ) : Subgroup Γ where
  carrier := {σ | ∀ y, n • y = 0 → X.action σ y = y}
  one_mem' y _ := by rw [map_one]; rfl
  mul_mem' {a b} ha hb y hy := by
    calc X.action (a * b) y = X.action a (X.action b y) := by rw [map_mul]; rfl
      _ = y := by rw [hb y hy, ha y hy]
  inv_mem' {a} ha y hy := by
    calc X.action a⁻¹ y = X.action a⁻¹ (X.action a y) := by rw [ha y hy]
      _ = X.action (a⁻¹ * a) y := by rw [map_mul]; rfl
      _ = y := by rw [inv_mul_cancel, map_one]; rfl

end Kernel

variable {K : AuxStruct297} {e : aux_sym_4014 →+* ℂ}

def aux_decl_66 (e : aux_sym_4014 →+* ℂ) (H : Subgroup (SchemeGaloisNs.aux_sym_34 (e '' K))) : AuxStruct297 where
  carrier := {x | ∀ σ ∈ H, σ.1 (e x) = e x}
  mul_mem' {a b} ha hb σ hσ := by rw [map_mul, map_mul, ha σ hσ, hb σ hσ]
  one_mem' σ _ := by rw [map_one, map_one]
  add_mem' {a b} ha hb σ hσ := by rw [map_add, map_add, ha σ hσ, hb σ hσ]
  zero_mem' σ _ := by rw [map_zero, map_zero]
  algebraMap_mem' q σ _ := by rw [eq_ratCast (algebraMap ℚ aux_sym_4014) q, map_ratCast, map_ratCast]
  inv_mem' a ha σ hσ := by rw [map_inv₀, map_inv₀, ha σ hσ]

theorem iff_of_complex_lem_102 {S : Set aux_sym_4014} {σ : RingAut ℂ} : σ ∈ SchemeGaloisNs.aux_sym_34 (e '' S) ↔ ∀ x ∈ S, σ (e x) = e x :=
  Set.forall_mem_image

theorem aux_lem_31132 {H : Subgroup (SchemeGaloisNs.aux_sym_34 (e '' K))} {N : AuxStruct297} (hKN : K ≤ N)
    (hN : ∀ σ : SchemeGaloisNs.aux_sym_34 (e '' K), (∀ x ∈ N, σ.1 (e x) = e x) → σ ∈ H) {z : ℂ} (hz : ∀ σ ∈ H, σ.1 z = z) :
    ∃ x ∈ N, e x = z := by
  obtain ⟨n, hn⟩ := aux_mem_lem_2754 1 (N.toSubfield.map e) (x := z) fun σ hσ => by
    have hσ' : ∀ x ∈ N, σ (e x) = e x := fun x hx => hσ _ (Subfield.mem_map.2 ⟨x, hx, rfl⟩)
    exact hz ⟨σ, iff_of_complex_lem_102.2 fun x hx => hσ' x (hKN hx)⟩ (hN _ hσ')
  rw [one_pow, pow_one] at hn
  obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.1 hn
  exact ⟨x, hx, rfl⟩

theorem aux_lem_17797 (N : AuxStruct297) [Normal ℚ N] (σ : RingAut ℂ) : ∃ s : N ≃ₐ[ℚ] N, ∀ x : N, σ (e x) = e (s x) := by
  let : Algebra N ℂ := (e.comp (algebraMap N aux_sym_4014)).toAlgebra
  have : IsScalarTower ℚ N ℂ := IsScalarTower.of_algebraMap_eq fun q => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, eq_ratCast (algebraMap ℚ ℂ), eq_ratCast (algebraMap ℚ N),
      map_ratCast, map_ratCast]
  let ϕ : aux_sym_4014 →ₐ[ℚ] ℂ := ((σ : ℂ →+* ℂ).comp e).toRatAlgHom
  exact ⟨ϕ.restrictNormal' N, fun x => (ϕ.restrictNormal_commutes N x).symm⟩

theorem mem_of_subgroup_lem_21 {H : Subgroup (SchemeGaloisNs.aux_sym_34 (e '' K))} {N : AuxStruct297} [Normal ℚ N] [FiniteDimensional ℚ N]
    (hN : ∀ τ : SchemeGaloisNs.aux_sym_34 (e '' K), (∀ x ∈ N, τ.1 (e x) = e x) → τ ∈ H) {σ : SchemeGaloisNs.aux_sym_34 (e '' K)}
    (hσ : ∀ x ∈ aux_decl_66 e H, σ.1 (e x) = e x) : σ ∈ H := by
  let aux_sym_5258 : Subgroup (N ≃ₐ[ℚ] N) :=
    { carrier := {s | ∃ τ ∈ H, ∀ x : N, τ.1 (e x) = e (s x)}
      one_mem' := ⟨1, H.one_mem, fun _ => rfl⟩
      mul_mem' := by
        rintro s₁ s₂ ⟨τ₁, h₁, e₁⟩ ⟨τ₂, h₂, e₂⟩
        exact ⟨τ₁ * τ₂, H.mul_mem h₁ h₂, fun x => by
          change τ₁.1 (τ₂.1 (e x)) = e (s₁ (s₂ x))
          rw [e₂, e₁]⟩
      inv_mem' := by
        rintro s ⟨τ, h, h_step_19898⟩
        refine ⟨τ⁻¹, H.inv_mem h, fun x => ?_⟩
        change τ.1.symm (e x) = e (s.symm x)
        rw [RingEquiv.symm_apply_eq, h_step_19898, AlgEquiv.apply_symm_apply] }
  obtain ⟨s, hs⟩ := aux_lem_17797 (e := e) N σ.1
  have aux_sym_6943 (x : N) (hx : x ∈ IntermediateField.fixedField aux_sym_5258) : (x : aux_sym_4014) ∈ aux_decl_66 e H := fun τ hτ => by
    obtain ⟨t, ht⟩ := aux_lem_17797 (e := e) N τ.1
    rw [ht, (IntermediateField.mem_fixedField_iff _ _).1 hx t ⟨τ, hτ, ht⟩]
  have aux_sym_8090 : s ∈ aux_sym_5258 := by
    rw [← IntermediateField.fixingSubgroup_fixedField aux_sym_5258, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply Subtype.ext
    apply e.injective
    rw [← hs]
    exact hσ _ (aux_sym_6943 x hx)
  obtain ⟨τ, hτ, h_step_19898⟩ := aux_sym_8090
  have hρ : τ⁻¹ * σ ∈ H := hN _ fun x hx => by
    change τ.1.symm (σ.1 (e x)) = e x
    rw [RingEquiv.symm_apply_eq]
    exact (hs ⟨x, hx⟩).trans (h_step_19898 ⟨x, hx⟩).symm
  simpa using H.mul_mem hτ hρ

theorem finrank_le_lem [NumberField K] {H : Subgroup (SchemeGaloisNs.aux_sym_34 (e '' K))} (H₀ : H.index ≠ 0) (hKL : K ≤ aux_decl_66 e H)
    [FiniteDimensional ℚ (aux_decl_66 e H)] : finrank ℚ (aux_decl_66 e H) ≤ finrank ℚ K * H.index := by
  have : Finite (SchemeGaloisNs.aux_sym_34 (e '' K) ⧸ H) := Nat.finite_of_card_ne_zero H₀
  have : Countable (aux_decl_66 e H) := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  choose h_step_36836 h_step_29290 using fun φ : aux_decl_66 e H →ₐ[ℚ] ℂ => aux_eq_lem_4319 (e.comp (algebraMap (aux_decl_66 e H) aux_sym_4014)) (φ : _ →+* ℂ)
  choose h_step_15318 h_step_45491 using fun ψ : K →ₐ[ℚ] ℂ => aux_eq_lem_4319 (e.comp (algebraMap K aux_sym_4014)) (ψ : K →+* ℂ)
  let γ (φ : aux_decl_66 e H →ₐ[ℚ] ℂ) : SchemeGaloisNs.aux_sym_34 (e '' K) :=
    ⟨(h_step_15318 (φ.comp (IntermediateField.inclusion hKL)))⁻¹ * h_step_36836 φ, iff_of_complex_lem_102.2 fun x hx => by
      change (h_step_15318 (φ.comp (IntermediateField.inclusion hKL))).symm (h_step_36836 φ (e x)) = e x
      rw [RingEquiv.symm_apply_eq]
      exact (h_step_29290 φ ⟨x, hKL hx⟩).trans (h_step_45491 (φ.comp (IntermediateField.inclusion hKL)) ⟨x, hx⟩).symm⟩
  have inj : Function.Injective fun φ : aux_decl_66 e H →ₐ[ℚ] ℂ =>
      (φ.comp (IntermediateField.inclusion hKL), (γ φ : SchemeGaloisNs.aux_sym_34 (e '' K) ⧸ H)) := by
    intro φ φ' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [QuotientGroup.eq] at h₂
    have e₁ : ((γ φ)⁻¹ * γ φ').1 = (h_step_36836 φ)⁻¹ * h_step_36836 φ' := by
      simp only [γ, Subgroup.coe_mul, Subgroup.coe_inv, h₁]
      group
    ext x
    have hx := x.2 _ h₂
    rw [e₁] at hx
    change (h_step_36836 φ).symm (h_step_36836 φ' (e x)) = e x at hx
    rw [RingEquiv.symm_apply_eq] at hx
    exact (h_step_29290 φ x).symm.trans (hx.symm.trans (h_step_29290 φ' x))
  have c := Nat.card_le_card_of_injective _ inj
  rwa [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := K →ₐ[ℚ] ℂ), AlgHom.card,
    AlgHom.card] at c


section Theta
variable {g M : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g 1 Γ}

theorem aux_eq_lem_1014 (g₀ : g ≠ 0) (M₀ : M ≠ 0) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) :
    σ.1 (ex (1 / M ^ 2)) = ex (1 / M ^ 2) := by
  have M₁ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  let i : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  let u : Fin g → ℚ := (M : ℚ)⁻¹ • Pi.single i 1
  have aux_sym_5846 (m : ℕ) (c : aux_sym_9092 (Fin g)) (h : m • c ∈ AuxStruct291 (Fin g)) : m • c ∈ X.lattice := by
    simpa using X.exponent _ h
  have int (m : ℕ) (j : Fin g) : ∃ z : ℤ, m * (M : ℚ) * u j = z := by
    by_cases h : j = i
    · exact ⟨m, by simp [u, h, M₁]⟩
    · exact ⟨0, by simp [u, h]⟩
  have ha : M • ((u, 0) : aux_sym_9092 (Fin g)) ∈ X.lattice := aux_sym_5846 _ _ (MvpolyMatrixNs52.aux_sym_208.2
    ⟨fun j => (int 1 j).imp fun z hz => by simpa using hz, fun _ => ⟨0, by simp⟩⟩)
  have hb : M • ((0, u) : aux_sym_9092 (Fin g)) ∈ X.lattice := aux_sym_5846 _ _ (MvpolyMatrixNs52.aux_sym_208.2
    ⟨fun _ => ⟨0, by simp⟩, fun j => (int 1 j).imp fun z hz => by simpa using hz⟩)
  have mv (c : aux_sym_9092 (Fin g)) (hc : M ^ 3 • c ∈ AuxStruct291 (Fin g)) : AuxNs3684 (X.action σ) (2 * M) c c := by
    refine hσ _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    convert aux_sym_5846 _ _ hc using 1
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    push_cast
    field_simp
  have hu (j : Fin g) : ∃ z : ℤ, ((M ^ 3 : ℕ) : ℚ) * u j = z := (int (M ^ 2) j).imp fun z hz => by
    rw [← hz]; push_cast; ring
  have p := aux_eq_lem_10131 (X := X) (σ := σ) M₀ ha hb
    (mv _ (MvpolyMatrixNs52.aux_sym_208.2 ⟨fun j => (hu j).imp fun z hz => by simpa using hz, fun _ => ⟨0, by simp⟩⟩))
    (mv _ (MvpolyMatrixNs52.aux_sym_208.2 ⟨fun _ => ⟨0, by simp⟩, fun j => (hu j).imp fun z hz => by simpa using hz⟩))
  have s : ((aux_sym_4960 ((u, 0) : aux_sym_9092 (Fin g)) (0, u) : ℚ) : ℂ) = 1 / M ^ 2 := by
    simp [aux_sym_4960, u, i]
    ring
  rwa [s] at p

theorem complex_eq_lem_581 (M₀ : M ≠ 0) (hM : Even M) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) :
    ∃ μ : ℂ, ∀ b, σ.1 (aux_sym_1156 M X.Ω b) = μ * aux_sym_1156 M X.Ω b := by
  obtain ⟨d, -, hd⟩ := complex_ne_zero_lem_31 (X := X) (σ := σ) M₀ hM fun y hy => hσ y (by
    rwa [show 2 * (M ^ 2 * 1 ^ 2) ^ 2 = 2 * M ^ 4 by ring] at hy)
  refine ⟨d, fun b => ?_⟩
  obtain ⟨n, -, hn⟩ := hd _ (AuxNs6624.aux_lem_6700 M₀ b) 0
  have h := hn 0 (by simp [AuxNs3684])
  have e₀ : aux_sym_167 X.Ω M (aux_sym_9366 b) (aux_sym_152 0) = aux_sym_1156 M X.Ω b := by
    rw [← AuxNs6624.aux_eq_lem_5015 (X := X)]
    simp [matrixComplexDef_182, aux_sym_152, aux_eq_lem_13289 X.aux_sym_5808, aux_sym_79, aux_sym_1156, ← Pi.zero_def, Prod.mk_zero_zero, aux_eq_zero_lem_719, aux_sym_6445.aux_eq_lem_5043]
  rw [← e₀]
  simpa using h

theorem aux_lem_9724 (hM : 4 ∣ M) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) : X.AuxNs5301 σ (matrixComplexDef_182 4 X.Ω) := by
  obtain ⟨m, rfl⟩ := hM
  obtain ⟨d, d₀, hd⟩ := complex_ne_zero_lem_31 (X := X) (σ := σ) (r := 4) (by norm_num) ⟨2, rfl⟩
    fun y hy => hσ y (by rw [show 2 * (4 * m) ^ 4 = m ^ 4 * (2 * (4 ^ 2 * 1 ^ 2) ^ 2) by ring, mul_smul, hy, smul_zero])
  exact ⟨d, d₀, fun b => by rw [AuxNs6624.aux_eq_lem_5015 (X := X)]; exact hd _ (AuxNs6624.aux_lem_6700 (by norm_num) b)⟩

end Theta

end IntermediateFieldNumberFieldNs5

open IntermediateFieldNumberFieldNs5 in
theorem aux_sym_10687 : finrankAlgHomDef_8 := by
  intro K _ e G M W G₀ M₀ hM hW
  set H := kernel W (2 * M ^ 4)
  obtain ⟨H₁, h_step_29268, h_step_38104, h_step_42569⟩ := AuxNs6624.aux_ne_zero_lem_853 W (n := 2 * M ^ 4) (by positivity)
  have le₁ : H₁ ≤ H := fun σ hσ => h_step_42569 σ hσ
  have H₀ : H.index ≠ 0 := ne_zero_of_dvd_ne_zero h_step_29268 (Subgroup.index_dvd_of_le le₁)
  have bound : H.index ≤ auxDef_13393 G 1 M := by
    refine (Nat.le_of_dvd (Nat.pos_of_ne_zero h_step_29268) (Subgroup.index_dvd_of_le le₁)).trans (h_step_38104.trans_eq ?_)
    unfold auxDef_13393
    congr 3
    ring
  obtain ⟨Z, aux_sym_5944⟩ := hW (2 * M ^ 4) (by positivity)
  let F : AuxStruct297 := K ⊔ IntermediateField.adjoin ℚ (Z : Set aux_sym_4014)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Z : Set aux_sym_4014)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_sup _ _
  let N : AuxStruct297 := IntermediateField.normalClosure ℚ F aux_sym_4014
  have aux_sym_7040 : F ≤ N := IntermediateField.le_normalClosure F
  have aux_sym_10863 : K ≤ N := le_sup_left.trans aux_sym_7040
  have hN (σ : SchemeGaloisNs.aux_sym_34 (e '' K)) (hσ : ∀ x ∈ N, σ.1 (e x) = e x) : σ ∈ H :=
    aux_sym_5944 σ fun z hz => hσ z (aux_sym_7040 (le_sup_right (a := K) (IntermediateField.subset_adjoin ℚ _ hz)))
  set L := aux_decl_66 e H
  have aux_sym_2597 : K ≤ L := fun x hx σ _ => iff_of_complex_lem_102.1 σ.2 x hx
  have aux_sym_4588 : L ≤ N := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := aux_lem_31132 aux_sym_10863 hN (z := e x) hx
    exact e.injective hyx ▸ hy
  have : FiniteDimensional ℚ L :=
    FiniteDimensional.of_injective (IntermediateField.inclusion aux_sym_4588).toLinearMap (IntermediateField.inclusion aux_sym_4588).injective
  have : NumberField L := {}
  have aux_sym_5768 {z : ℂ} (hz : ∀ σ ∈ H, σ.1 z = z) : z ∈ (e.comp (algebraMap L aux_sym_4014)).range := by
    obtain ⟨x, -, rfl⟩ := aux_lem_31132 aux_sym_10863 hN hz
    exact ⟨⟨x, hz⟩, rfl⟩
  obtain ⟨ζ, hζ⟩ := aux_sym_5768 fun σ hσ => aux_eq_lem_1014 G₀ M₀ hσ
  have hM₂ : Even M := even_iff_two_dvd.2 ((by norm_num : (2 : ℕ) ∣ 4).trans hM)
  obtain ⟨y, hy⟩ := AuxNs303.exists_of_ring_hom_subgroup_lem (H.map (SchemeGaloisNs.aux_sym_34 (e '' K)).subtype) (e.comp (algebraMap L aux_sym_4014))
    (fun z hz => aux_sym_5768 fun σ hσ => hz _ (Subgroup.mem_map_of_mem _ hσ)) (aux_sym_1156 M W.Ω) fun σ hσ => by
      obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.1 hσ
      exact complex_eq_lem_581 M₀ hM₂ hτ
  refine ⟨L, ‹_›, ⟨W.Ω, e.comp (algebraMap L aux_sym_4014), y, W.aux_sym_5808, ⟨ζ, hζ⟩, hy⟩, aux_sym_2597,
    (finrank_le_lem H₀ aux_sym_2597).trans (Nat.mul_le_mul_left _ bound), rfl, rfl, fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩⟩
  · exact aux_lem_9724 hM (mem_of_subgroup_lem_21 hN (iff_of_complex_lem_102.1 hσ))
  · exact iff_of_complex_lem_102.2 fun x hx => hx σ hσ


end AuxNs4304.AuxNs108
