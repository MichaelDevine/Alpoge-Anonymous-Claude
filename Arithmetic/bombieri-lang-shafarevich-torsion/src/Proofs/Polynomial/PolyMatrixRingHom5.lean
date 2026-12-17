import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly24
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.P

open Filter Topology UpperHalfPlane Metric ModularForm
open scoped MatrixGroups

noncomputable section

abbrev aux_sym_4746 : Type := Germ (𝓝 (0 : ℂ)) ℂ

def AuxStruct4 : Subring aux_sym_4746 where
  carrier := {f | ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (g : aux_sym_4746) = f}
  mul_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g * h, hg.mul hh, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g + h, hg.add hh, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨-g, hg.neg, rfl⟩

def AuxStruct4.const (c : ℂ) : AuxStruct4 := ⟨((fun _ => c : ℂ → ℂ) : aux_sym_4746), ⟨fun _ => c, analyticAt_const, rfl⟩⟩

def ev : AuxStruct4 →+* ℂ := Germ.valueRingHom.comp AuxStruct4.subtype

def aux_sym_987 : AuxStruct4 := ⟨((fun t => t : ℂ → ℂ) : aux_sym_4746), ⟨fun t => t, analyticAt_id, rfl⟩⟩

theorem complex_tendsto_lem_4 (e : ℕ+) : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 ((0 : ℂ) ^ (e : ℕ))) :=
    (continuous_pow (e : ℕ)).tendsto 0
  rwa [zero_pow (PNat.ne_zero e)] at h

def ringHomComplexDef_31 (e : ℕ+) : aux_sym_4746 →+* aux_sym_4746 where
  toFun f := f.compTendsto (fun t : ℂ => t ^ (e : ℕ)) (complex_tendsto_lem_4 e)
  map_one' := rfl
  map_mul' f g := Germ.inductionOn₂ f g fun _ _ => rfl
  map_zero' := rfl
  map_add' f g := Germ.inductionOn₂ f g fun _ _ => rfl

def aux_sym_5212 (e : ℕ+) : AuxStruct4 →+* AuxStruct4 :=
  ((ringHomComplexDef_31 e).comp AuxStruct4.subtype).codRestrict AuxStruct4 (by
    rintro ⟨_, g, hg, rfl⟩
    refine ⟨g ∘ fun t : ℂ => t ^ (e : ℕ), AnalyticAt.comp_of_eq hg (analyticAt_id.pow _) ?_, ?_⟩
    · simp [PNat.ne_zero e]
    · exact (Germ.coe_compTendsto g (complex_tendsto_lem_4 e)).symm)

def aux_sym_262 (f : AuxStruct4) : ℂ → ℂ := Quotient.out (f : aux_sym_4746)

theorem complex_eq_lem_432 (f : AuxStruct4) : ((aux_sym_262 f : ℂ → ℂ) : aux_sym_4746) = f := Quotient.out_eq _

theorem aux_lem_23434 (f : AuxStruct4) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ aux_sym_262 f =ᶠ[𝓝 0] g := by
  obtain ⟨g, hg, hgf⟩ := f.2
  refine ⟨g, hg, Germ.coe_eq.mp ?_⟩
  rw [complex_eq_lem_432, hgf]

def aux_decl_609 (F : Polynomial AuxStruct4) (s : ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (F.natDegree + 1), Polynomial.C (aux_sym_262 (F.coeff j) s) * Polynomial.X ^ j

theorem aux_sym_904 (c : ℂ) : ev (AuxStruct4.const c) = c := rfl

theorem aux_eq_zero_lem_2010 : ev aux_sym_987 = 0 := rfl

theorem aux_eq_lem_2963 (e : ℕ+) (f : AuxStruct4) : ev (aux_sym_5212 e f) = ev f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  show (g ∘ fun t : ℂ => t ^ (e : ℕ)) 0 = g 0
  simp [PNat.ne_zero e]

theorem aux_eq_lem_7895 (e : ℕ+) : aux_sym_5212 e aux_sym_987 = aux_sym_987 ^ (e : ℕ) := by
  apply Subtype.ext
  show ((((fun t : ℂ => t) ∘ fun t : ℂ => t ^ (e : ℕ)) : ℂ → ℂ) : aux_sym_4746) =
    ((fun t : ℂ => t : ℂ → ℂ) : aux_sym_4746) ^ (e : ℕ)
  rw [← Germ.coe_pow]
  rfl

theorem aux_sym_324 {n : ℕ} (z : Fin n → ℂ) : aux_sym_47 (fun _ => 1) z = z := by
  funext k
  simp [aux_sym_47, aux_sym_1354]

theorem aux_ne_zero_lem_810 : aux_sym_987 ≠ 0 := by
  intro h
  have h1 : ((fun t : ℂ => t : ℂ → ℂ) : aux_sym_4746) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : aux_sym_4746) :=
    congrArg Subtype.val h
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h1)
  obtain ⟨t, ht, ht'⟩ := (h2.and self_mem_nhdsWithin).exists
  exact ht' (Set.mem_singleton_iff.mpr ht)

def aux_sym_10283 : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (fun τ => discriminant τ / E₄ τ ^ 3)

def aux_sym_6704 : Prop :=
  (DifferentiableOn ℂ aux_sym_5590 AuxNs14 ∧
      DifferentiableOn ℂ (fun z => discriminant (UpperHalfPlane.ofComplex z)) AuxNs14) ∧
    (∀ (γ : SL(2, ℤ)) (τ : ℍ), aux_sym_8934 (γ • τ) = aux_sym_8934 τ ∧
      discriminant (γ • τ) =
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ 12 * discriminant τ) ∧
    (∀ aux_sym_3129 : ℝ, 0 < aux_sym_3129 → ∃ C : ℝ, ∀ τ : ℍ, aux_sym_3129 ≤ τ.im →
      ‖discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im)) ∧
    AnalyticAt ℂ aux_sym_10283 0 ∧ aux_sym_10283 0 = 0 ∧
    ∃ aux_sym_3415 C : ℝ, ∀ z : ℂ, aux_sym_3415 ≤ z.im →
      aux_sym_5590 z * aux_sym_10283 (aux_sym_2758 z) = 1 ∧ 2 * Real.pi * z.im - C ≤ Real.log ‖aux_sym_5590 z‖

def aux_sym_2033 : Prop := Function.Surjective aux_sym_8934

def aux_sym_3518 (L : PeriodPair) : ℂ := 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)

def auxDef_10027 : Prop :=
  ∀ L L' : PeriodPair, L.g₂ = L'.g₂ → L.g₃ = L'.g₃ → L.lattice = L'.lattice

def complexDef_480 : Prop :=
  (∀ L : PeriodPair, 0 < (L.ω₂ / L.ω₁).im → aux_sym_3518 L = aux_sym_5590 (L.ω₂ / L.ω₁)) ∧
    (∀ (L : PeriodPair) (l : ℂ), aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l →
      aux_sym_3518 L = (aux_sym_8266.aux_sym_7379 l).c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 l).Δ) ∧
    ∀ L L' : PeriodPair, aux_sym_3518 L = aux_sym_3518 L' →
      ∃ s : ℂ, s ≠ 0 ∧ (L'.lattice : Set ℂ) = (fun z => s * z) '' (L.lattice : Set ℂ)

def auxDef_10666 : Prop := ∀ τ τ' : ℍ, aux_sym_8934 τ = aux_sym_8934 τ' → ∃ γ : SL(2, ℤ), τ' = γ • τ

def aux_sym_8014 : Prop := auxDef_10027 ∧ complexDef_480 ∧ auxDef_10666

def AuxNs49 : Prop :=
  (∀ (e e' : ℕ+) (f : AuxStruct4), aux_sym_5212 e (aux_sym_5212 e' f) = aux_sym_5212 (e * e') f) ∧
    (∀ f : AuxStruct4, f ≠ 0 → ∃ (k : ℕ) (u : AuxStruct4), IsUnit u ∧ f = aux_sym_987 ^ k * u) ∧
    (∀ u : AuxStruct4, IsUnit u → ∃ g : AuxStruct4, (u : aux_sym_4746) = Germ.map Complex.exp (g : aux_sym_4746)) ∧
    IsDomain AuxStruct4

def aux_sym_918 : Prop :=
  ∀ (F : Polynomial AuxStruct4) (aux_sym_3129 : ℂ), (F.map ev).rootMultiplicity aux_sym_3129 = 1 →
    ∃ y : AuxStruct4, ev y = aux_sym_3129 ∧ F.IsRoot y

def polyComplexDef_18 : Prop :=
  ∀ (F : Polynomial AuxStruct4) (aux_sym_3129 : ℂ), F.map ev ≠ 0 → (F.map ev).IsRoot aux_sym_3129 →
    ∃ (e : ℕ+) (y : AuxStruct4), ev y = aux_sym_3129 ∧ (F.map (aux_sym_5212 e)).IsRoot y

def polyMultisetProdDef : Prop :=
  ∀ F : Polynomial AuxStruct4, F.Monic →
    ∃ (e : ℕ+) (m : Multiset AuxStruct4),
      F.map (aux_sym_5212 e) = (m.map fun a => Polynomial.X - Polynomial.C a).prod

def polyComplexEventuallyDef : Prop :=
  ∀ F : Polynomial AuxStruct4, F ≠ 0 →
    ∃ (e : ℕ+) (m : Multiset AuxStruct4), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ w : ℂ,
      (aux_decl_609 F (s ^ (e : ℕ))).IsRoot w →
        ∃ y ∈ m, w = aux_sym_262 y s / aux_sym_262 F.leadingCoeff (s ^ (e : ℕ))

def aux_sym_3199 : Prop := polyComplexDef_18 ∧ polyMultisetProdDef ∧ polyComplexEventuallyDef

def nhdsDef_6 : Prop :=
  ∀ h y : AuxStruct4, h ≠ 0 → ev h = 0 → ev y = 0 →
    ∃ (m : ℕ+) (ψ : AuxStruct4), ev ψ = 0 ∧ (fun s => aux_sym_262 h (aux_sym_262 ψ s)) =ᶠ[𝓝 0] aux_sym_262 (aux_sym_5212 m y)

def complexDef_225 : Prop :=
  ∀ a b : AuxStruct4, b ≠ 0 → ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : AuxStruct4),
    (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ aux_sym_3415 : ℝ, ∀ u : ℂ, aux_sym_3415 ≤ u.im →
      aux_sym_262 a (aux_sym_2758 u ^ ((e * m : ℕ+) : ℕ)) / aux_sym_262 b (aux_sym_2758 u ^ ((e * m : ℕ+) : ℕ)) =
        aux_sym_5590 ((e' : ℂ) * u + aux_sym_262 φ (aux_sym_2758 u))

def aux_sym_7320 : Prop := nhdsDef_6 ∧ complexDef_225

def aux_decl_683 : Prop :=
  ∀ (n : ℕ) (V : AuxStruct209 n) (i : Fin n), i ∈ V.S → ∀ z0 ∈ AuxNs14,
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ 𝓑 : Set (AuxStruct203 n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      (∀ z : Fin n → ℂ, (∀ k, z k ∈ AuxNs14) → aux_sym_3524 z ∈ V.V → 0 < ‖z i - z0‖ → ‖z i - z0‖ < ρ →
        ∃ β ∈ 𝓑, ∃ u ∈ R, ∃ γ : Fin n → SL(2, ℤ), γ i = 1 ∧ z = aux_sym_47 γ (β.β u)) ∧
      ∀ β ∈ 𝓑, ∀ w : ℂ, 0 < ‖w - z0‖ → ‖w - z0‖ < ρ → ∃ u ∈ AuxNs14, β.β u i = w

def aux_decl_800 : Prop :=
  ∀ (n : ℕ) (V : AuxStruct209 n) (i : Fin n), i ∈ V.S →
    ∃ Y : ℝ, ∃ 𝓑 : Set (AuxStruct203 n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V ∧ 0 < β.e i) ∧
      (∀ z : Fin n → ℂ, (∀ k, z k ∈ AuxNs14) → aux_sym_3524 z ∈ V.V → Y < (z i).im →
        ∃ β ∈ 𝓑, ∃ u ∈ R, ∃ γ : Fin n → SL(2, ℤ),
          γ i ∈ Subgroup.zpowers ModularGroup.T ∧ z = aux_sym_47 γ (β.β u)) ∧
      ∀ β ∈ 𝓑, ∀ w : ℂ, Y < w.im → ∃ u ∈ AuxNs14, β.β u i = w

def aux_sym_2948 : Prop := aux_decl_683 ∧ aux_decl_800

def aux_sym_2651 : Prop :=
  ∀ (n : ℕ) (V : AuxStruct209 n), V.S.Nonempty →
    ∃ 𝓑 : Set (AuxStruct203 n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      ∃ aux_sym_1489 : Set (Fin n → ℂ), aux_sym_1489.Finite ∧ V.V ⊆ aux_sym_1489 ∪ ⋃ β ∈ 𝓑, aux_sym_3524 '' (β.β '' R)

def auxDef_4911 : Prop := AuxNs49 ∧ aux_sym_918 ∧ aux_sym_3199 ∧ aux_sym_7320 ∧ aux_sym_2948 ∧ aux_sym_2651

def auxDef_7048 : Prop := aux_sym_6704 → aux_sym_2033 → aux_sym_8014 → auxDef_4911

end

end aux_sym_1422.P
