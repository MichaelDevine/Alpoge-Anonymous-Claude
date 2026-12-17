import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.F

noncomputable section

open Filter Topology

abbrev aux_sym_10496 : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

abbrev X (N ℓ : ℕ) : Type := (Fin N → ℂ) × (Fin ℓ → ℂ)

abbrev finsetDef_114 (α : Type) : Type := ℕ → Finset α

abbrev AuxNs274 (N ℓ : ℕ) : Type := finsetDef_114 (X N ℓ)

def aux_sym_2758 (w : ℂ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)

def aux_sym_5128 (T : ℕ → ℝ) (m : ℕ) : ℝ := Real.log (T m) ^ 2

def aux_sym_7508 {α : Type} (S : finsetDef_114 α) (P : ℕ → α → Prop) : Prop :=
  ∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, P m x

def aux_sym_6058 {α : Type} (T : ℕ → ℝ) (S : finsetDef_114 α) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ m in aux_sym_10496, T m ^ η ≤ ((S m).card : ℝ)

def AuxNs3941 {α : Type} (S' S : finsetDef_114 α) : Prop := ∀ m, S' m ⊆ S m

def Base {N ℓ : ℕ} (T : ℕ → ℝ) (S : AuxNs274 N ℓ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ aux_sym_7508 S (fun m x => ‖x.1‖ ≤ T m ^ (-η))

structure aux_sym_5591 (ℓ : ℕ) where
  r : ℕ
  p : ℕ
  lam : ℕ → Fin r → ℂ
  c : ℕ → Fin p → ℂ
  κ : Fin p → Fin ℓ → ℚ
  aux_sym_5045 : ∀ m j, c m j ≠ 0
  aux_sym_4491 : Tendsto lam aux_sym_10496 (𝓝 0)

def aux_sym_5591.aux_sym_344 {ℓ : ℕ} (π : aux_sym_5591 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) : Fin π.p → ℂ :=
  fun j => π.c m j * aux_sym_2758 (∑ i, ((π.κ j i : ℚ) : ℂ) * E i)

abbrev aux_sym_5591.W {ℓ : ℕ} (π : aux_sym_5591 ℓ) (N : ℕ) : Type :=
  (Fin π.r → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ)

def aux_sym_5591.arg {N ℓ : ℕ} (π : aux_sym_5591 ℓ) (m : ℕ) (x : X N ℓ) : π.W N :=
  (π.lam m, π.aux_sym_344 m x.2, x.1)

def aux_sym_7570 {N ℓ : ℕ} (T : ℕ → ℝ) (π : aux_sym_5591 ℓ) (S : AuxNs274 N ℓ) : Prop :=
  ∀ C : ℝ, aux_sym_7508 S (fun m x => ‖π.aux_sym_344 m x.2‖ ≤ T m ^ (-C))

def AuxNs62 {ℓ : ℕ} (π' π : aux_sym_5591 ℓ) : Prop :=
  ∃ R : (Fin π'.r → ℂ) × (Fin π'.p → ℂ) → (Fin π.r → ℂ) × (Fin π.p → ℂ),
    AnalyticAt ℂ R 0 ∧ R 0 = 0 ∧
      ∀ᶠ m in aux_sym_10496, ∀ E : Fin ℓ → ℂ, (π.lam m, π.aux_sym_344 m E) = R (π'.lam m, π'.aux_sym_344 m E)

def complexAnalyticNhdsDef {N ℓ : ℕ} (π : aux_sym_5591 ℓ) (S : AuxNs274 N ℓ) (Φ : π.W N → ℂ) (f : ℕ → X N ℓ → ℂ) : Prop :=
  AnalyticAt ℂ Φ 0 ∧ ∃ γ : ℕ → ℂ, (∀ m, γ m ≠ 0) ∧
    aux_sym_7508 S (fun m x => f m =ᶠ[𝓝 x] fun y => γ m * Φ (π.arg m y))

def complexDef_440 {N ℓ : ℕ} (T : ℕ → ℝ) (S : AuxNs274 N ℓ) (f : ℕ → X N ℓ → ℂ) : Prop :=
  ∃ (π : aux_sym_5591 ℓ) (Φ : π.W N → ℂ), aux_sym_7570 T π S ∧ complexAnalyticNhdsDef π S Φ f

def aux_sym_6659 {N : ℕ} (j : ℕ) (t : Fin N → ℂ) : Fin N → ℂ := fun i => if (i : ℕ) < j then 0 else t i

def aux_sym_7117 (N : ℕ) (j : ℕ) : Fin N → ℂ := fun i => if (i : ℕ) = j then 1 else 0

def aux_sym_2032 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ)
    (Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) : Prop :=
  Φ =ᶠ[𝓝 0] fun w => Φ (w.1, w.2.1, A.symm (aux_sym_6659 j (A w.2.2)))

def aux_decl_562 {N ℓ : ℕ} (T : ℕ → ℝ) (S : AuxNs274 N ℓ) (s : ℕ) (π : aux_sym_5591 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) : Prop :=
  s ≤ N ∧ aux_sym_7570 T π S ∧ ∀ j : Fin s,
    AnalyticAt ℂ (P j) 0 ∧ aux_sym_2032 A j (P j) ∧
      ¬ ((fun u : ℂ => P j (0, 0, u • A.symm (aux_sym_7117 N j))) =ᶠ[𝓝 0] fun _ => 0) ∧
      aux_sym_7508 S (fun m x => P j (π.arg m x) = 0 ∧
        fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (aux_sym_7117 N j)) ≠ 0)

def AuxStruct14 {N ℓ : ℕ} (T : ℕ → ℝ) (S : AuxNs274 N ℓ) (s : ℕ) : Prop :=
  ∃ (π : aux_sym_5591 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ), aux_decl_562 T S s π A P

def aux_sym_4529 {N ℓ s : ℕ} (π : aux_sym_5591 ℓ) (P : Fin s → π.W N → ℂ) (m : ℕ) : Set (X N ℓ) :=
  {y | ∀ j, P j (π.arg m y) = 0}

def auxDef_2642 {N ℓ : ℕ} (T : ℕ → ℝ) (S : AuxNs274 N ℓ) : Prop :=
  ∃ κ : Fin ℓ → ℚ, κ ≠ 0 ∧ ∀ᶠ m in aux_sym_10496, ∃ c : ℝ, ∀ x ∈ S m,
    |(∑ i, ((κ i : ℚ) : ℂ) * x.2 i).im - c| ≤ aux_sym_5128 T m

theorem aux_lem_6888 {α : Type} (S : finsetDef_114 α) : AuxNs3941 S S := fun _ => subset_rfl

theorem aux_lem_8854 {α : Type} {S : finsetDef_114 α} {P Q : ℕ → α → Prop} (h : aux_sym_7508 S P)
    (hPQ : ∀ m x, P m x → Q m x) : aux_sym_7508 S Q :=
  h.mono fun m hm x hx => hPQ m x (hm x hx)

theorem aux_lem_25635 {α : Type} {S S' : finsetDef_114 α} {P : ℕ → α → Prop} (h : aux_sym_7508 S P) (hs : AuxNs3941 S' S) :
    aux_sym_7508 S' P :=
  h.mono fun m hm x hx => hm x (hs m hx)

theorem finset_of_tendsto_filter_lem {α : Type} (T : ℕ → ℝ) (hT : Tendsto T aux_sym_10496 atTop) :
    ¬ aux_sym_6058 T (fun _ => (∅ : Finset α)) := by
  rintro ⟨η, -, h⟩
  have h2 : ∀ᶠ m in aux_sym_10496, 1 ≤ T m := hT.eventually_ge_atTop 1
  obtain ⟨m, hm, h1⟩ := (h.and h2).exists
  have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  simp at hm
  linarith

end

end aux_sym_2662.F
