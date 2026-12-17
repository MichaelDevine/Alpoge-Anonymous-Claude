import Proofs.LinearMap.LinearMapComplexAnalytic2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.F

noncomputable section

open Filter Topology

def aux_sym_10288 {aux_sym_4414 : Type} {ℓ : ℕ} (κ : aux_sym_4414 → Fin ℓ → ℚ) (β : aux_sym_4414 →₀ ℕ) : Fin ℓ → ℚ :=
  β.sum fun j n => (n : ℚ) • κ j

def mono {ι : Type} (v : ι → ℂ) (α : ι →₀ ℕ) : ℂ := α.prod fun i n => v i ^ n

def complexAnalyticNhdsDef_2 : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ), AnalyticAt ℂ P 0 →
    analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞) →
    ∀ f : (Option Y → ℂ) → ℂ, AnalyticAt ℂ f 0 →
      ∃ (h : (Option Y → ℂ) → ℂ) (r : Fin μ → (Y → ℂ) → ℂ),
        AnalyticAt ℂ h 0 ∧ (∀ i, AnalyticAt ℂ (r i) 0) ∧
          f =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, r i (fun y => w (some y)) * w none ^ (i : ℕ)

def complexAnalyticEventuallyDef_6 : Prop :=
  ∀ (Λ I aux_sym_4414 : Type) [Fintype Λ] [Fintype I] [Fintype aux_sym_4414] (ℓ : ℕ)
    (lt : (aux_sym_4414 →₀ ℕ) → (aux_sym_4414 →₀ ℕ) → Prop), IsStrictTotalOrder (aux_sym_4414 →₀ ℕ) lt →
    (∀ a b c, lt a b → lt (a + c) (b + c)) → (∀ b, b ≠ 0 → lt 0 b) →
    ∀ κ : aux_sym_4414 → Fin ℓ → ℚ,
    ∃ (r : ℕ) (β β' : Fin r → (aux_sym_4414 →₀ ℕ)),
      (∀ i, lt (β' i) (β i) ∧ aux_sym_10288 κ (β i) = aux_sym_10288 κ (β' i)) ∧
      ∀ Φ : (Λ → ℂ) × (I → ℂ) × (aux_sym_4414 → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
        ∃ (A : Finset ((I →₀ ℕ) × (aux_sym_4414 →₀ ℕ)))
          (a : (I →₀ ℕ) × (aux_sym_4414 →₀ ℕ) → (Λ → ℂ) × (Fin r → ℂ) → ℂ)
          (U : (I →₀ ℕ) × (aux_sym_4414 →₀ ℕ) → (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (aux_sym_4414 → ℂ) → ℂ),
          Set.InjOn (aux_sym_10288 κ) (Prod.snd '' (A : Set ((I →₀ ℕ) × (aux_sym_4414 →₀ ℕ)))) ∧
          (∀ q ∈ A, AnalyticAt ℂ (a q) 0 ∧ AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1) ∧
          ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (aux_sym_4414 → ℂ)),
            (∀ i, mono w.2.2.2 (β i) = w.2.1 i * mono w.2.2.2 (β' i)) →
            Φ (w.1, w.2.2.1, w.2.2.2) =
              ∑ q ∈ A, a q (w.1, w.2.1) * mono w.2.2.1 q.1 * mono w.2.2.2 q.2 * U q w

def complexAnalyticEventuallyDef_14 : Prop :=
  ∀ (Λ aux_sym_4414 I : Type) [Fintype Λ] [Fintype aux_sym_4414] [Fintype I] [DecidableEq I]
    (φ : (Λ → ℂ) × (aux_sym_4414 → ℂ) × (I → ℂ) → ℂ), AnalyticAt ℂ φ 0 → ∀ n' : ℕ,
    ∃ (C : ℝ) (c : (I → Fin n') → (Λ → ℂ) → ℂ), (∀ α, AnalyticAt ℂ (c α) 0) ∧
      ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (aux_sym_4414 → ℂ) × (I → ℂ)), (∀ α, ‖c α w.1‖ ≤ C) ∧
        ‖φ w - ∑ α : I → Fin n',
            (if ∑ i, (α i : ℕ) < n' then c α w.1 * ∏ i, w.2.2 i ^ (α i : ℕ) else 0)‖ ≤
          C * (‖w.2.2‖ ^ n' + ‖w.2.1‖)

def matrixDetFinrankDef_4 : Prop :=
  ∀ (M r : ℕ) (h : (Fin M → ℂ) → (Fin r → ℂ)), AnalyticAt ℂ h 0 →
    (∀ (k : ℕ) (I : Fin k → Fin r) (J : Fin k → Fin M),
      (Matrix.of fun a b => fderiv ℂ h 0 (Pi.single (J b) 1) (I a)).det = 0 →
      ∀ᶠ y in 𝓝 0, (Matrix.of fun a b => fderiv ℂ h y (Pi.single (J b) 1) (I a)).det = 0) →
    Module.finrank ℂ (LinearMap.range (fderiv ℂ h 0).toLinearMap) < M →
    ∃ γ : ℂ → (Fin M → ℂ), AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ u in 𝓝 0, h (γ u) = h 0

def auxDef_10371 : Prop := complexAnalyticNhdsDef_2 ∧ complexAnalyticEventuallyDef_6 ∧ complexAnalyticEventuallyDef_14 ∧ matrixDetFinrankDef_4

def tendstoEventuallyFilterDef : Prop :=
  ∀ (α : Type) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ (S : finsetDef_114 α) (ι : Type) [Fintype ι]
    (F : ι → finsetDef_114 α), aux_sym_6058 T S → (∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, ∃ i, x ∈ F i m) →
    ∃ (i : ι) (S' : finsetDef_114 α), AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ AuxNs3941 S' (F i)

def tendstoEventuallyFilterDef_2 : Prop :=
  ∀ (α : Type) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ (S : finsetDef_114 α) (η : ℝ), 0 < η →
    (∀ᶠ m in aux_sym_10496, T m ^ η ≤ ((S m).card : ℝ)) →
    ∀ aux_sym_5928 : ℕ → Finset (Finset α),
      (∀ᶠ m in aux_sym_10496, ((aux_sym_5928 m).card : ℝ) ≤ T m ^ (η / 2) ∧ ∀ x ∈ S m, ∃ B ∈ aux_sym_5928 m, x ∈ B) →
      ∃ S' : finsetDef_114 α, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ ∀ᶠ m in aux_sym_10496, ∃ B ∈ aux_sym_5928 m, S' m ⊆ B

theorem exists_of_tendsto_eventually_lem (h : tendstoEventuallyFilterDef) (N ℓ : ℕ) (T : ℕ → ℝ) (hT : Tendsto T aux_sym_10496 atTop) (S : AuxNs274 N ℓ)
    (ι : Type) [Fintype ι] (F : ι → AuxNs274 N ℓ) (hS : aux_sym_6058 T S)
    (hF : ∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, ∃ i, x ∈ F i m) :
    ∃ (i : ι) (S' : AuxNs274 N ℓ), AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ AuxNs3941 S' (F i) :=
  h (X N ℓ) T hT S ι F hS hF

theorem eventually_mem_of_tendsto_filter_lem (h : tendstoEventuallyFilterDef_2) (N ℓ : ℕ) (T : ℕ → ℝ) (hT : Tendsto T aux_sym_10496 atTop) (S : AuxNs274 N ℓ)
    (η : ℝ) (hη : 0 < η) (hS : ∀ᶠ m in aux_sym_10496, T m ^ η ≤ ((S m).card : ℝ))
    (aux_sym_5928 : ℕ → Finset (Finset (X N ℓ)))
    (hc : ∀ᶠ m in aux_sym_10496, ((aux_sym_5928 m).card : ℝ) ≤ T m ^ (η / 2) ∧ ∀ x ∈ S m, ∃ B ∈ aux_sym_5928 m, x ∈ B) :
    ∃ S' : AuxNs274 N ℓ, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ ∀ᶠ m in aux_sym_10496, ∃ B ∈ aux_sym_5928 m, S' m ⊆ B :=
  h (X N ℓ) T hT S η hη hS aux_sym_5928 hc

def tendstoEventuallyNhdsDef : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ (S : AuxNs274 N ℓ) (π : aux_sym_5591 ℓ) (Q : π.W N → Prop),
    Base T S → aux_sym_7570 T π S → (∀ᶠ w in 𝓝 (0 : π.W N), Q w) →
      aux_sym_7508 S (fun m x => ∀ᶠ y in 𝓝 x, Q (π.arg m y))

def auxDef_11680 : Prop := ∀ (ℓ : ℕ) (h_step_53238 π' π : aux_sym_5591 ℓ), AuxNs62 h_step_53238 π' → AuxNs62 π' π → AuxNs62 h_step_53238 π

def auxDef_13497 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S : AuxNs274 N ℓ) (π₁ π₂ : aux_sym_5591 ℓ),
    ∃ π : aux_sym_5591 ℓ, AuxNs62 π π₁ ∧ AuxNs62 π π₂ ∧ (aux_sym_7570 T π₁ S → aux_sym_7570 T π₂ S → aux_sym_7570 T π S)

def complexDef_315 : Prop :=
  ∀ (N ℓ : ℕ) (S : AuxNs274 N ℓ) (π' π : aux_sym_5591 ℓ) (Φ : π.W N → ℂ) (f : ℕ → X N ℓ → ℂ),
    AuxNs62 π' π → complexAnalyticNhdsDef π S Φ f → ∃ Φ' : π'.W N → ℂ, complexAnalyticNhdsDef π' S Φ' f

def linearMapComplexTendstoDef_2 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ (S : AuxNs274 N ℓ) (s : ℕ) (π' π : aux_sym_5591 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    aux_decl_562 T S s π A P → AuxNs62 π' π → aux_sym_7570 T π' S →
      ∃ P' : Fin s → π'.W N → ℂ, aux_decl_562 T S s π' A P' ∧ ∀ᶠ m in aux_sym_10496, aux_sym_4529 π' P' m = aux_sym_4529 π P m

def complexTendstoNhdsDef_10 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S : AuxNs274 N ℓ) (π : aux_sym_5591 ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ),
    Tendsto μ aux_sym_10496 (𝓝 0) →
      ∃ π' : aux_sym_5591 ℓ, AuxNs62 π' π ∧ (∃ e : Fin k → Fin π'.r, ∀ m i, π'.lam m (e i) = μ m i) ∧
        (aux_sym_7570 T π S → aux_sym_7570 T π' S)

def complexTendstoFilterDef : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ (S : AuxNs274 N ℓ) (π : aux_sym_5591 ℓ) (k : ℕ)
    (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ), (∀ m i, c' m i ≠ 0) →
      ∃ π' : aux_sym_5591 ℓ, AuxNs62 π' π ∧
        (∃ e : Fin k → Fin π'.p, ∀ i, π'.κ (e i) = κ' i ∧ ∀ m, π'.c m (e i) = c' m i) ∧
        (aux_sym_7570 T π S →
          (∀ C : ℝ, aux_sym_7508 S (fun m x => ∀ i,
            ‖c' m i * aux_sym_2758 (∑ l, ((κ' i l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C))) →
          aux_sym_7570 T π' S)

def complexTendstoNhdsDef_7 : Prop :=
  ∀ (ℓ : ℕ) (π : aux_sym_5591 ℓ) (j : Fin π.p) (b : ℕ → ℂ), (∀ m, b m ≠ 0) → Tendsto b aux_sym_10496 (𝓝 0) →
    ∃ π' : aux_sym_5591 ℓ, AuxNs62 π' π ∧ (∃ e : Fin π'.r, ∀ m, π'.lam m e = b m) ∧
      ∃ e' : Fin π'.p, π'.κ e' = π.κ j ∧ ∀ m, π'.c m e' = π.c m j / b m

def aux_sym_5591.complexTendstoNhdsDef_6 {ℓ : ℕ} (π : aux_sym_5591 ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (aux_sym_6910 : Tendsto (fun m => Fin.append (π.lam m) (b m)) aux_sym_10496 (𝓝 0)) : aux_sym_5591 ℓ where
  r := π.r + π.p
  p := π.p
  lam := fun m => Fin.append (π.lam m) (b m)
  c := fun m j => π.c m j / b m j
  κ := π.κ
  aux_sym_5045 := fun m j => div_ne_zero (π.aux_sym_5045 m j) (hb m j)
  aux_sym_4491 := aux_sym_6910

def complexTendstoEventuallyDef_3 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ (S : AuxNs274 N ℓ) (π : aux_sym_5591 ℓ)
    (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0), Tendsto b aux_sym_10496 (𝓝 0) →
    (∀ᶠ m in aux_sym_10496, ∀ j, ‖(b m j)⁻¹‖ ≤ T m) →
    ∃ aux_sym_6910 : Tendsto (fun m => Fin.append (π.lam m) (b m)) aux_sym_10496 (𝓝 0),
      AuxNs62 (π.complexTendstoNhdsDef_6 b hb aux_sym_6910) π ∧ (aux_sym_7570 T π S → aux_sym_7570 T (π.complexTendstoNhdsDef_6 b hb aux_sym_6910) S)

def auxDef_5500 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ (S : AuxNs274 N ℓ) (f g : ℕ → X N ℓ → ℂ),
    complexDef_440 T S f → complexDef_440 T S g → complexDef_440 T S (fun m x => f m x + g m x)

def auxDef_3733 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ (S : AuxNs274 N ℓ) (f g : ℕ → X N ℓ → ℂ),
    complexDef_440 T S f → complexDef_440 T S g → complexDef_440 T S (fun m x => f m x * g m x)

def complexTendstoFilterDef_2 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ (S : AuxNs274 N ℓ) (a : ℕ → ℂ)
    (f : ℕ → X N ℓ → ℂ), complexDef_440 T S f → complexDef_440 T S (fun m x => a m * f m x)

def complexDerivTendstoDef_3 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ (S : AuxNs274 N ℓ) (f : ℕ → X N ℓ → ℂ),
    Base T S → complexDef_440 T S f → ∀ v : X N ℓ, complexDef_440 T S (fun m x => fderiv ℂ (f m) x v)

def tendstoFilterDef_2 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ S : AuxNs274 N ℓ,
    complexDef_440 T S (fun _ _ => 1) ∧ ∀ i : Fin N, complexDef_440 T S (fun _ x => x.1 i)

def complexDef_75 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S S' : AuxNs274 N ℓ) (f : ℕ → X N ℓ → ℂ),
    AuxNs3941 S' S → complexDef_440 T S f → complexDef_440 T S' f

def linearMapComplexTendstoDef_3 : Prop :=
  auxDef_10371 → ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ (S : AuxNs274 N ℓ) (π : aux_sym_5591 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) (f : ℕ → X N ℓ → ℂ),
    aux_sym_6058 T S → Base T S → aux_decl_562 T S s π A P → complexDef_440 T S f →
    aux_sym_7508 S (fun m x => f m x = 0 ∧ ∃ᶠ y in 𝓝[aux_sym_4529 π P m] x, f m y ≠ 0) →
    ∃ S' : AuxNs274 N ℓ, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ (auxDef_2642 T S' ∨ AuxStruct14 T S' (s + 1))

def aux_sym_4354 : Prop :=
  ∀ (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ (p : ℕ) (v : ℕ → Fin p → ℝ),
    ∃ s : ℕ → Fin p → ℝ, (∀ j, Tendsto (fun m => s m j) aux_sym_10496 atTop) ∧
      (∀ᶠ m in aux_sym_10496, ∀ j, s m j ≤ Real.log (T m)) ∧
      ∀ γ : Fin p → ℤ, γ ≠ 0 →
        Tendsto (fun m => |∑ j, (γ j : ℝ) * (v m j - s m j)|) aux_sym_10496 atTop

def linearMapComplexAnalyticDef_3 {r p N s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) : Prop :=
  s ≤ N ∧ ∀ j : Fin s, AnalyticAt ℂ (P j) 0 ∧ aux_sym_2032 A j (P j) ∧
    ¬ ((fun u : ℂ => P j (0, 0, u • A.symm (aux_sym_7117 N j))) =ᶠ[𝓝 0] fun _ => 0)

def linearMapComplexAnalyticDef_6 : Prop :=
  ∀ (r p N s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ), linearMapComplexAnalyticDef_3 A P →
    ∃ (n : ℕ) (M : Fin n → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
      (∀ γ, AnalyticAt ℂ (M γ) 0) ∧
      ∀ Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
        ∃ (φ : Fin n → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ)
          (H : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
          (∀ γ, AnalyticAt ℂ (φ γ) 0 ∧ aux_sym_2032 A s (φ γ)) ∧ (∀ j, AnalyticAt ℂ (H j) 0) ∧
          Φ =ᶠ[𝓝 0] fun w => ∑ γ, φ γ w * M γ w + ∑ j, H j w * P j w

def linearMapComplexAnalyticDef_7 : Prop :=
  ∀ (r p N s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ), linearMapComplexAnalyticDef_3 A P →
    ∀ Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
      ∃ (d : ℕ) (c : Fin d → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
        (∀ i, AnalyticAt ℂ (c i) 0 ∧ aux_sym_2032 A s (c i)) ∧
        ∀ᶠ w in 𝓝 0, (∀ j, P j w = 0) → Φ w ^ d + ∑ i, c i w * Φ w ^ (i : ℕ) = 0

def auxDef_12942 : Prop :=
  auxDef_10371 → ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ (S : AuxNs274 N ℓ) (π : aux_sym_5591 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) (Φ : π.W N → ℂ),
    aux_sym_6058 T S → Base T S → aux_decl_562 T S s π A P → AnalyticAt ℂ Φ 0 → aux_sym_2032 A s Φ →
    aux_sym_7508 S (fun m x => Φ (π.arg m x) = 0 ∧ ∃ᶠ y in 𝓝 x, Φ (π.arg m y) ≠ 0) →
    ∃ S' : AuxNs274 N ℓ, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ (auxDef_2642 T S' ∨ AuxStruct14 T S' (s + 1))

def auxDef_825 : Prop := aux_sym_4354 → linearMapComplexAnalyticDef_6 → linearMapComplexAnalyticDef_7 → auxDef_12942 → auxDef_10371 → linearMapComplexTendstoDef_3

def aux_sym_4627 {N ℓ s : ℕ} (π : aux_sym_5591 ℓ) (P : Fin s → π.W N → ℂ) (m : ℕ) (j : Fin s) : X N ℓ → ℂ :=
  fun y => P j (π.arg m y)

def linearMapComplexDef_3 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) : X N ℓ := (A.symm (aux_sym_7117 N k), 0)

abbrev aux_sym_10561 (N s ℓ : ℕ) : Type := Fin (N - s) ⊕ Fin ℓ

def linearMapComplexDef_45 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) : aux_sym_10561 N s ℓ → X N ℓ :=
  Sum.elim (fun k => (A.symm (aux_sym_7117 N (s + k)), 0)) (fun k => (0, aux_sym_7117 ℓ k))

def linearMapComplexDef_24 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z : X N ℓ) : aux_sym_10561 N s ℓ → ℂ :=
  Sum.elim (fun k => A z.1 ⟨s + k.1, by have := k.isLt; omega⟩) (fun k => z.2 k)

def aux_sym_1891 {N ℓ s : ℕ} (π : aux_sym_5591 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (m : ℕ) (y : X N ℓ) : ℂ :=
  (Matrix.of fun j k : Fin s => fderiv ℂ (aux_sym_4627 π P m j) y (linearMapComplexDef_3 A k)).det

def matrixDetLinearMapDef_8 {N ℓ s : ℕ} (π : aux_sym_5591 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (h : X N ℓ →ₗ[ℂ] ℂ) (m : ℕ) (i : aux_sym_10561 N s ℓ) (y : X N ℓ) : ℂ :=
  (Matrix.of fun a b : Option (Fin s) =>
    a.elim (h (b.elim (linearMapComplexDef_45 A s i) fun k => linearMapComplexDef_3 A k))
      fun j => fderiv ℂ (aux_sym_4627 π P m j) y (b.elim (linearMapComplexDef_45 A s i) fun k => linearMapComplexDef_3 A k)).det

def linearMapComplexAnalyticDef_8 : Prop :=
  ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ (S : AuxNs274 N ℓ) (π : aux_sym_5591 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → aux_decl_562 T S s π A P →
    aux_sym_7508 S (fun m x => aux_sym_1891 π A P m x ≠ 0 ∧
      ∃ Ψ : (aux_sym_10561 N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ aux_sym_4529 π P m ∧ linearMapComplexDef_24 A s (Ψ y) = linearMapComplexDef_24 A s x + y) ∧
        ∀ (h : X N ℓ →ₗ[ℂ] ℂ) (i : aux_sym_10561 N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) * aux_sym_1891 π A P m (Ψ y) =
            matrixDetLinearMapDef_8 π A P h m i (Ψ y))

def linearMapComplexTendstoDef : Prop :=
  ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ (S : AuxNs274 N ℓ) (π : aux_sym_5591 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → aux_decl_562 T S s π A P →
    ∀ (h : ℕ → X N ℓ →ₗ[ℂ] ℂ) (i : aux_sym_10561 N s ℓ), complexDef_440 T S (fun m => matrixDetLinearMapDef_8 π A P (h m) m i)

def complexDef_378 {N ℓ k : ℕ} (T : ℕ → ℝ) (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∀ i, ∃ z : ℤ, ((T m : ℝ) : ℂ) * x.1 (J i) = (z : ℂ)

def AuxNs459 : Prop :=
  auxDef_10371 → ∀ (N ℓ s k : ℕ) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ (S : AuxNs274 N ℓ) (π : aux_sym_5591 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → aux_decl_562 T S s π A P → 1 ≤ k → N - s + 1 ≤ k →
    ∀ J : Fin k → Fin N, Function.Injective J → aux_sym_7508 S (complexDef_378 T J) →
      ∃ D : ℕ, ∀ᶠ m in aux_sym_10496, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
        ∀ x ∈ S m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0

def complexDef_213 : Prop :=
  auxDef_10371 → ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ (S : AuxNs274 N ℓ) (π : aux_sym_5591 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin N → π.W N → ℂ),
    ℓ = 0 → aux_sym_6058 T S → Base T S → aux_decl_562 T S N π A P → False

def complexDef_427 : Prop :=
  auxDef_10371 → ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ (S : AuxNs274 N ℓ) (π : aux_sym_5591 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin N → π.W N → ℂ),
    aux_sym_6058 T S → Base T S → aux_decl_562 T S N π A P →
    ∃ S' : AuxNs274 N ℓ, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧
      ∀ C : ℝ, ∀ᶠ m in aux_sym_10496, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)

def mvpolyComplexDerivDef_5 : Prop :=
  ∀ (N ℓ a h_step_35232 k : ℕ) (T : ℕ → ℝ), Tendsto T aux_sym_10496 atTop → ∀ S : AuxNs274 N ℓ, aux_sym_6058 T S → Base T S →
    ∀ f : Fin a → ℕ → X N ℓ → ℂ, (∀ i, complexDef_440 T S (f i)) → (∀ i, aux_sym_7508 S (fun m x => f i m x = 0)) →
    ∀ h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_step_35232 → ℂ), h_step_35232 ≤ ℓ →
    ∀ J : Fin k → Fin N, Function.Injective J → aux_sym_7508 S (complexDef_378 T J) →
    ∃ S' : AuxNs274 N ℓ, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧
      (auxDef_2642 T S' ∨
       (1 ≤ k ∧ ∃ D : ℕ, ∀ᶠ m in aux_sym_10496, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
          ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0) ∨
       (0 < ℓ ∧ ℓ = h_step_35232 ∧ ∀ C : ℝ, ∀ᶠ m in aux_sym_10496, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m,
          ‖x.1 - t0‖ ≤ T m ^ (-C)) ∨
       aux_sym_7508 S' (fun m x => ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
               ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
                 (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
       (1 ≤ k ∧ aux_sym_7508 S' (fun m x => ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
          ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
            (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i)))

def AuxNs5739 : Prop :=
  auxDef_10371 → tendstoEventuallyFilterDef → tendstoEventuallyFilterDef_2 → tendstoEventuallyNhdsDef → auxDef_11680 → auxDef_13497 → complexDef_315 → linearMapComplexTendstoDef_2 → complexTendstoNhdsDef_10 → complexTendstoFilterDef → complexTendstoNhdsDef_7 →
    auxDef_5500 → auxDef_3733 → complexTendstoFilterDef_2 → complexDerivTendstoDef_3 → tendstoFilterDef_2 → complexDef_75 → linearMapComplexTendstoDef_3 → linearMapComplexAnalyticDef_8 → linearMapComplexTendstoDef → AuxNs459 → complexDef_213 → complexDef_427 → mvpolyComplexDerivDef_5

theorem aux_lem_24374 : complexDef_75 := by
  intro N ℓ T S S' f hs hf
  obtain ⟨π, Φ, hA, hΦ, γ, hγ, h_step_23016⟩ := hf
  exact ⟨π, Φ, fun C => aux_lem_25635 (hA C) hs, hΦ, γ, hγ, aux_lem_25635 h_step_23016 hs⟩

theorem aux_lem_23191 : auxDef_11680 := by
  intro ℓ h_step_53238 π' π ⟨R₁, hR₁, h_step_39134, h₁⟩ ⟨R₂, hR₂, h_step_13675, h₂⟩
  refine ⟨R₂ ∘ R₁, ?_, by simp [h_step_39134, h_step_13675], ?_⟩
  · exact AnalyticAt.comp (by rw [h_step_39134]; exact hR₂) hR₁
  · filter_upwards [h₁, h₂] with m hm₁ hm₂ E
    rw [hm₂ E, hm₁ E]
    rfl

end

end aux_sym_2662.F
