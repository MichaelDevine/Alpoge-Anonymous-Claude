import Proofs.WittSubspace.AllDegreesFormCalculusWittSubspaceNs46Part3

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70

abbrev WittSubspaceStruct70 (ι : Type) (s : ℕ) : Type := ι ⊕ Fin s ⊕ Fin s

abbrev WittSubspaceStruct158 (κ : Type) (s : ℕ) : Type := κ ⊕ Fin s

variable {R : Type} [CommRing R] {ι κ : Type} {s : ℕ}

def mvpolyPolyDef_1106 (z : ι → R) (U V : Fin s → R) : WittSubspaceStruct70 ι s → R := Sum.elim z (Sum.elim U V)

def mvpolyPolyMvpolyDef_82 (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) : WittSubspaceStruct158 κ s →
    MvPolynomial (WittSubspaceStruct70 ι s) R :=
  Sum.elim (fun i => rename Sum.inl (ρ i))
    fun j => C (m j) * X (Sum.inl (u j)) - X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j))

def IsWittSubspaceLtPred54 (u : ℕ → ι) (s : ℕ) : ℕ → WittSubspaceStruct70 ι s := fun j =>
  if h : j < s then Sum.inr (Sum.inl ⟨j, h⟩) else Sum.inl (u j)

def wittSubspaceDef_492 (τ : ι → ℝ) : WittSubspaceStruct70 ι s → ℝ := Sum.elim (fun l => τ l / 2) fun _ => 1 / 4

def wittSubspaceDef_442 (k : ℕ) : ℕ := 8 * k ^ 2

def finrankExpDef_2 (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F)

def IsInfPlaceLePred2 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) : Prop :=
  ∀ w : InfinitePlace F, finrankExpDef_2 F * c ≤ w (x : F) ∧ w (x : F) ≤ 3 * finrankExpDef_2 F * c

def wittSubspaceDef_466 (K : Type) [CommRing K] (n : ℕ) {ι ι' : Type} (f : ι → ι') :
    CoreArithmeticNs16 K (fun _ : ι => n) →ₐ[K] CoreArithmeticNs16 K (fun _ : ι' => n) :=
  rename fun v : ConvexMeasureNs106 (fun _ : ι => n) => (⟨(f v.1.1, v.1.2), v.2⟩ : ConvexMeasureNs106 (fun _ : ι' => n))

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end

end

section

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville MvPolynomial NumberField WittSubspaceNs70

def InfPlaceIdealNormIdealStruct6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F)
      (N : InfinitePlace F → ℝ), I ≠ 0 →
    (∀ w, 0 < N w) → ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, finrankExpDef_2 F * N w ≤ w u ∧ w u ≤ 3 * finrankExpDef_2 F * N w

def ExpStruct26 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 →
    ∃ v : 𝓞 F, v ≠ 0 ∧ IsInfPlaceLePred2 (u * v) (Real.exp (logNorm u))

def LogNormStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ), 1 ≤ finrankExpDef_2 F * c →
      IsInfPlaceLePred2 x c →
    (∀ φ : F →+* ℂ, house (x : F) ≤ 3 * ‖φ x‖) ∧ house (x : F) ≤ 3 * finrankExpDef_2 F * c ∧
    Real.log (finrankExpDef_2 F * c) ≤ logNorm x ∧ logNorm x ≤ Real.log (3 * finrankExpDef_2 F * c)

def LogNormStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 → ∃ U V M : 𝓞 F,
    M * u = U * V ∧ M ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ logNorm u ≤ logNorm U ∧
    logHeightFinrankDef_2 U ≤ logHeightFinrankDef_2 u + Real.log (9 * finrankExpDef_2 F) ∧ logHeightFinrankDef_2 V ≤ logHeightFinrankDef_2 u + Real.log (9 * finrankExpDef_2 F) ∧
    logHeightFinrankDef_2 M ≤ Real.log (9 * finrankExpDef_2 F ^ 2) ∧ logNorm M ≤ Real.log (9 * finrankExpDef_2 F ^ 2)

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def IsPrimeEqPred90 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν ν' κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : CoreArithmeticNs16 K (fun _ : ν => n) →ₐ[K] CoreArithmeticNs16 K (fun _ : ν' => n)) (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ν => n))
    (r' : ArtinGaloisNs1088 p κ' (CoreArithmeticNs16 K fun _ : ν' => n)) (τ : ν → ℝ) (τ' : ν' → ℝ) (γ γ' : ℕ → ℝ)
    (U : ℕ → φ → CoreArithmeticNs16 K fun _ : ν => n) (U' : ℕ → φ → CoreArithmeticNs16 K fun _ : ν' => n),
    (IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ IsSubmoduleAbsLePred p (fun _ : ν' => n) K 1 k' →
    (∀ j < s, (IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 k ⊓ IsSubmoduleAbsLePred p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      IsSubmoduleAbsLePred p (fun _ : ν' => n) K 1 k' ⊓ IsSubmoduleAbsLePred p (fun _ : ν' => n) K τ' (γ' j)) →
    (submoduleAbsDef_20 p K n k r).map ψ.toLinearMap ≤ submoduleAbsDef_20 p K n k' r' →
    (∀ j < s, ∀ f, Submodule.span K {ψ (U j f)} * (IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤
      (Submodule.span K {U' j f} ⊔ submoduleAbsDef_20 p K n k' r') * IsSubmoduleAbsLePred p (fun _ : ν' => n) K 1 k') →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def IsPrimeLePred28 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (ω : ι → ℝ)
      (ω' : ι' → ℝ)
    (c γ : ℝ), 0 ≤ c → (∀ l, ω' (f l) = c * ω l) →
    (IsSubmoduleAbsLePred p (fun _ : ι => n) K ω γ).map (wittSubspaceDef_466 K n f).toLinearMap ≤
        IsSubmoduleAbsLePred p (fun _ : ι' => n) K ω' (c * γ) ∧
    (IsSubmoduleAbsLePred4 p (fun _ : ι => n) K ω γ).map (wittSubspaceDef_466 K n f).toLinearMap ≤
        IsSubmoduleAbsLePred4 p (fun _ : ι' => n) K ω' (c * γ)

def IsPrimeEqPred114 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S]
      (ι ι' : Type) (n : ℕ)
    (f : ι → ι') (z : ArtinGaloisNs1088 p ι' S) (G : CoreArithmeticNs16 K fun _ : ι => n),
    ev K (fun _ : ι' => n) z (wittSubspaceDef_466 K n f G) = ev K (fun _ : ι => n) (fun l => z (f l)) G

def IsPrimeEqPred34 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (l : ι),
    wittSubspaceDef_466 K n f (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K (X l)) = IsPolynomialRingsExistsPred102 p (fun _ : ι' => n) K (X (f l))

def IsWittMvpolyPolyEqPred6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι ι' : Type) (n : ℕ) (f : ι → ι') (P : MvPolynomial ι (WittSubspaceNs46 p)),
    eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι' => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (rename f P) =
      WittVector.map (wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n f).toRingHom
        (eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) P)

def WittSubspaceNs1050 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' κ κ' : Type) (n k k' : ℕ) (f : ι → ι')
      (e : κ → κ')
    (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (r' : ArtinGaloisNs1088 p κ' (CoreArithmeticNs16 K fun _ : ι' => n)), k ≤ k' →
    (∀ i, r' (e i) = WittVector.map (wittSubspaceDef_466 K n f).toRingHom (r i)) →
    (submoduleAbsDef_20 p K n k r).map (wittSubspaceDef_466 K n f).toLinearMap ≤ submoduleAbsDef_20 p K n k' r'

def WittSubspaceDegreesNs6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν κ : Type) (n k k' g : ℕ)
      (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ν => n)) (i : κ)
    (m : WittSubspaceNs46 p) (a b c : ν), 0 < n → IsUnit m → g ≤ k → 3 * k ≤ k' →
    r i = eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ν => n) (MatrixLinearNs370.AlgClosureLoc6 p))
        (C m * X a - X b * X c) →
    Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p (fun _ : ν => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X a) ^ g} *
        IsSubmoduleAbsLePred p (fun _ : ν => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k ≤
      (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p (fun _ : ν => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X b) ^ g} ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k' r) * IsSubmoduleAbsLePred p (fun _ : ν => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k'

def IsMvpolyPolyPrimeLePred18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) (n s k k' : ℕ) (z : ι → WittSubspaceNs46 p)
      (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (U V m : Fin s → WittSubspaceNs46 p),
    0 < n → 3 * k ≤ k' → (∀ j, IsUnit (m j)) → (∀ j < s, g j ≤ k) →
    IsMvpolyPolyPropPred136 p n s k' (mvpolyPolyDef_1106 z U V) (mvpolyPolyMvpolyDef_82 ρ u m) (IsWittSubspaceLtPred54 u s) g (wittSubspaceDef_492 τ)
        (fun j => γ j / 2) →
    IsMvpolyPolyPropPred136 p n s k z ρ u g τ γ

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville MvPolynomial NumberField WittSubspaceNs70

def LogStruct48 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι)
      (τ : ι → ℝ)
    (U V : Fin s → 𝓞 F), 0 < J → Real.log (9 * finrankExpDef_2 F) ≤ J / 4 →
    (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, logHeightFinrankDef_2 (U j) ≤ logHeightFinrankDef_2 (z (u j)) + Real.log (9 * finrankExpDef_2 F) ∧
      logHeightFinrankDef_2 (V j) ≤ logHeightFinrankDef_2 (z (u j)) + Real.log (9 * finrankExpDef_2 F)) →
    ∀ l, logHeightFinrankDef_2 (mvpolyPolyDef_1106 z U V l) ≤ wittSubspaceDef_492 τ l * (2 * J) ∧ wittSubspaceDef_492 τ l ≤ 1 / 4

def MvpolyPolyStruct178 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (s k Q Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (U V m : Fin s → 𝓞 F), 1 ≤ k → Q' ≤ Q → 0 < J →
    (∀ i, IsMvpolyPolySubmoduleLePred6 k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j : Fin s, m j * z (u j) = U j * V j ∧ (Q' : ℝ) * logHeightFinrankDef_2 (m j) ≤ 2 * J) →
    ∀ i, IsMvpolyPolySubmoduleLePred6 (wittSubspaceDef_442 k) Q' (2 * J) (mvpolyPolyMvpolyDef_82 ρ u m i) ∧ eval (mvpolyPolyDef_1106 z U V) (mvpolyPolyMvpolyDef_82 ρ u m i) = 0

def LogNormStruct6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s k : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι)
      (g : ℕ → ℕ)
    (γ : ℕ → ℝ) (M : 𝓞 F) (U V m : Fin s → 𝓞 F), 1 ≤ k → s ≤ k → 0 < J →
    k * Real.log (9 * finrankExpDef_2 F ^ 2) ≤ J →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) →
    M ≠ 0 → logNorm M ≤ k * J →
    (∀ j : Fin s, m j ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U j : F) ≤ 3 * ‖φ (U j)‖) ∧
      logNorm (z (u j)) ≤ logNorm (U j) ∧ logNorm (m j) ≤ Real.log (9 * finrankExpDef_2 F ^ 2)) →
    (∀ j < s, g j ≤ wittSubspaceDef_442 k ∧
      (∀ φ : F →+* ℂ, house ((mvpolyPolyDef_1106 z U V (IsWittSubspaceLtPred54 u s j) : 𝓞 F) : F) ≤
        3 * ‖φ ((mvpolyPolyDef_1106 z U V (IsWittSubspaceLtPred54 u s j) : 𝓞 F) : F)‖) ∧
      0 ≤ γ j / 2 ∧ γ j / 2 + 1 / (wittSubspaceDef_442 k : ℝ) ≤
          g j * (logNorm (mvpolyPolyDef_1106 z U V (IsWittSubspaceLtPred54 u s j)) / (2 * J))) ∧
    M * ∏ j, m j ≠ 0 ∧ logNorm (M * ∏ j, m j) ≤ (wittSubspaceDef_442 k : ℝ) * (2 * J)

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end

end

section

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville NumberField WittSubspaceNs70

namespace WittSubspaceNs842

lemma finrank_lt_lem_4 (F : Type) [Field F] [NumberField F] : 0 < finrankExpDef_2 F := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  unfold finrankExpDef_2
  positivity

lemma inf_place_exp_prop_of_ideal_norm_ideal_lem {F : Type} [Field F] [NumberField F] (u : 𝓞 F) :
    ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (logNorm u) ^ w.mult := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  rw [FractionalIdeal.absNorm_span_singleton, Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul,
    InfinitePlace.sum_mult_eq, logNorm, mul_div_cancel₀ _ hd.ne', artinGaloisDef,
    Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← Algebra.coe_norm_int]
  push_cast
  exact le_max_right _ _

end WittSubspaceNs842

theorem witt_subspace_ne_zero_lem_82 : ∀ (_ : InfPlaceIdealNormIdealStruct6), ExpStruct26 := by
  intro h F _ _ u hu
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu
  obtain ⟨x, hx, hxw⟩ := h F (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F))
      (fun _ => Real.exp (logNorm u))
    (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]) (fun _ => Real.exp_pos _)
        (WittSubspaceNs842.inf_place_exp_prop_of_ideal_norm_ideal_lem u)
  obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hx
  have hcast : ((u * v : 𝓞 F) : F) = v • (u : F) := by
    rw [Algebra.smul_def]; push_cast; ring
  refine ⟨v, ?_, fun w => by rw [hcast]; exact hxw w⟩
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have h1 := (hxw w).1
  rw [zero_smul, map_zero] at h1
  exact absurd h1 (not_le.mpr (mul_pos (WittSubspaceNs842.finrank_lt_lem_4 F) (Real.exp_pos _)))

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open NumberField

private lemma witt_subspace_le_of_inf_place_lem_12 {F : Type} [Field F] [NumberField F] (y : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ y‖ ≤ B) : house y ≤ B := by
  rw [house_eq_sup']
  have : Finset.univ.sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ y‖₊) ≤ ⟨B, hB⟩ :=
    Finset.sup'_le _ _ fun φ _ => (NNReal.coe_le_coe (r₂ := ⟨B, hB⟩)).mp (h φ)
  exact_mod_cast this

private lemma inf_place_prop_of_abs_prod_lem {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  push_cast
  rfl

private lemma finrank_abs_le_lem_10 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ)
    (hc : 1 ≤ finrankExpDef_2 F * c)
    (hx : IsInfPlaceLePred2 x c) :
    (finrankExpDef_2 F * c) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| ∧
      |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ (3 * finrankExpDef_2 F * c) ^ Module.finrank ℚ F := by
  rw [inf_place_prop_of_abs_prod_lem, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine ⟨Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_,
    Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_⟩
  · exact pow_le_pow_left₀ (by linarith) (hx w).1 _
  · exact pow_le_pow_left₀ (by positivity) (hx w).2 _

theorem witt_subspace_le_lem_204 : LogNormStruct4 := by
  intro F _ _ x c hc hx
  have hB : (0 : ℝ) ≤ 3 * finrankExpDef_2 F * c := by linarith
  have hconj : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 3 * finrankExpDef_2 F * c := fun φ => by
    rw [← InfinitePlace.apply]
    exact (hx _).2
  have h_step_hyp_7268 : house (x : F) ≤ 3 * finrankExpDef_2 F * c := witt_subspace_le_of_inf_place_lem_12 _ hB hconj
  obtain ⟨hlo, hhi⟩ := finrank_abs_le_lem_10 x c hc hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN1 : 1 ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := le_trans (one_le_pow₀ hc) hlo
  have combinatorics_graph_ne_zero_lem_98 : Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    simp only [Arithmetic2.artinGaloisDef, max_eq_right hN1]
  refine ⟨fun φ => ?_, h_step_hyp_7268, ?_, ?_⟩
  · refine h_step_hyp_7268.trans ?_
    have := (hx (InfinitePlace.mk φ)).1
    rw [InfinitePlace.apply] at this
    linarith
  · rw [Arithmetic2.AllDegreesForm.logNorm, combinatorics_graph_ne_zero_lem_98, le_div_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  · rw [Arithmetic2.AllDegreesForm.logNorm, combinatorics_graph_ne_zero_lem_98, div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hhi

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end

end

section

open NumberField Module
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

namespace CoreArithmeticNs2554

theorem finrank_log_eq_lem_8 (F : Type) [Field F] [NumberField F] :
    Real.log (finrankExpDef_2 F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + discrFinrankLogDef_4 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold finrankExpDef_2
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem finrank_lt_lem_4 (F : Type) [Field F] [NumberField F] : 0 < finrankExpDef_2 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold finrankExpDef_2
  positivity

end CoreArithmeticNs2554

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem matrix_linear_le_lem_1908 : IsPrimeEqPred90 := by
  intro p _ K _ ν ν' κ κ' φ n k k' s ψ r r' τ τ' γ γ' U U' hD hB h0 hU
  have key : ∀ j, j ≤ s →
      (null p K n k r τ γ U j).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [null]
    | succ j ih =>
      intro hj
      have hjs : j < s := hj
      have ih' := ih (Nat.le_of_succ_le hj)
      rw [null, null, Submodule.map_sup]
      refine sup_le_sup ih' ?_
      refine (Submodule.map_inf_le _).trans (inf_le_inf (hB j hjs) ?_)
      refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
      rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup, Submodule.sup_mul,
          Submodule.sup_mul]
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [Submodule.map_span, Set.image_singleton, AlgHom.toLinearMap_apply]
        have hA := hU j hjs f
        have hS : Submodule.span K {U' j f} ⊔ submoduleAbsDef_20 p K n k' r' ≤
            Submodule.span K {U' j f} ⊔ submoduleAbsDef_20 p K n k' r' ⊔ null p K n k' r' τ' γ' U' j :=
                le_sup_left
        exact hA.trans (mul_le_mul' hS le_rfl)
      · exact (mul_le_mul' h0 hD).trans (mul_le_mul' (le_sup_right.trans le_sup_left) le_rfl)
      · exact (mul_le_mul' ih' hD).trans (mul_le_mul' le_sup_right le_rfl)
  exact key s le_rfl

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem polynomial_rings_eq_lem_6334 : IsPrimeEqPred114 := by
  intro p _ K _ S _ _ ι ι' n f z G
  exact (aeval_rename _ _ G).trans rfl

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end
