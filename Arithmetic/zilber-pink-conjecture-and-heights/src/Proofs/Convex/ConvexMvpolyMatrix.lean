import Proofs.NumberField.NumberFieldMvpolyMatrix45

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.P
open aux_sym_9078 Matrix Complex
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_7103 aux_sym_10000 auxDef_2845)
variable {g : ℕ}

abbrev aux_sym_2711 (g : ℕ) := Fin g → ℂ
def AuxNs790 (F : aux_sym_2711 g → ℂ) : Prop := ∃ C : ℝ, ∀ u : Fin g → ℝ, ‖F fun i => u i‖ ≤ C * Real.exp (C * ‖u‖)
def aux_sym_10448 (Λ : ℕ) (a b : Fin g → ℝ) (F : aux_sym_2711 g → ℂ) (v : complexDef_360 g) : ℂ :=
  ∑' n : Fin g → ℤ, let u : aux_sym_2711 g := fun j => a j + Λ * n j
    F u * ex (u ⬝ᵥ sym v *ᵥ u / 2 + u ⬝ᵥ fun j => (b j : ℂ))
def aux_sym_3296 (M : ℕ) (c : aux_sym_6119 g M) (F : aux_sym_2711 g → ℂ) (v : complexDef_360 g) : ℂ :=
  ex ((∑ j, ((c (.inr j) : ℕ) : ℂ) * (c (.inl j) : ℕ)) / (2 * M ^ 2)) *
    aux_sym_10448 1 (fun j => -((c (.inr j) : ℕ) : ℝ) / M) (fun j => ((c (.inl j) : ℕ) : ℝ) / M) F v
def aux_sym_4578 (M : ℕ) (k : Fin g → ℤ) (c : aux_sym_6975 g → ℕ) (F : aux_sym_2711 g → ℂ) (v : complexDef_360 g) : ℂ :=
  aux_sym_10448 (M / 2) (fun j => k j - (c (.inr j) % 2 : ℕ) / M) (fun j => (c (.inl j) % 2 : ℕ) / M) F v
structure AuxNs1027 (μ : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ) : Prop where
  add : ∀ F F', AuxNs790 F → AuxNs790 F' → ∀ v ∈ aux_sym_7103 g, μ (F + F') v = μ F v + μ F' v
  smul : ∀ (z : ℂ) F v, μ (z • F) v = z * μ F v
  aux_sym_5420 : ∀ F, AuxNs790 F → AnalyticOnNhd ℂ (μ F) (aux_sym_7103 g)
  fld_388 : ∀ F, AuxNs790 F → ∀ v ∈ aux_sym_7103 g, ∀ Δ, fderiv ℂ (μ F) v Δ = Real.pi * I * μ (fun u => u ⬝ᵥ sym Δ *ᵥ u * F u) v
  gen : ∀ (w : aux_sym_2711 g) (k : ℕ), ∀ v ∈ aux_sym_7103 g, ∀ x : ℂ, HasDerivAt (fun x => μ (fun u => (u ⬝ᵥ w) ^ k * exp (u ⬝ᵥ x • w)) v)
    (μ (fun u => (u ⬝ᵥ w) ^ (k + 1) * exp (u ⬝ᵥ x • w)) v) x
def aux_sym_2758 (i : Option (Fin g)) : Fin g → ℤ := i.elim 0 fun i => Pi.single i 1
variable (M : ℕ)
def aux_sym_8380 (v : complexDef_360 g) : ℂ := aux_sym_4578 M 0 0 1 v
def aux_sym_5487 (v : complexDef_360 g) : aux_sym_3628 g := of fun i j => aux_sym_4578 M (aux_sym_2758 (some i)) 0 (fun u => u j) v / aux_sym_4578 M (aux_sym_2758 (some i)) 0 1 v
def aux_decl_370 (v : complexDef_360 g) : aux_sym_3628 g := of fun i j => aux_sym_4578 M 0 0 (fun u => u i * u j) v / aux_sym_8380 M v
def aux_sym_260 (v : complexDef_360 g) : aux_sym_3628 g := (aux_sym_5487 M v)⁻¹ᵀ * aux_decl_370 M v * (aux_sym_5487 M v)⁻¹
def aux_sym_6360 (k : Fin g → ℤ) (v : complexDef_360 g) : ℂ :=
  log (aux_sym_4578 M k 0 1 v / ex ((fun j => (k j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (k j : ℂ)) / 2)) / (2 * Real.pi * I)
def aux_sym_18 (v : complexDef_360 g) : complexDef_360 g := fun p => aux_sym_6360 M (aux_sym_2758 (some p.1.1) + aux_sym_2758 (some p.1.2)) v - aux_sym_6360 M (aux_sym_2758 (some p.1.1)) v -
  aux_sym_6360 M (aux_sym_2758 (some p.1.2)) v + aux_sym_6360 M 0 v
def aux_sym_4202 (v : complexDef_360 g) : AuxNs196 g ℂ := (fromBlocks 1 (sym v) 0 1 : AuxNs196 g ℂ) *
  (fromBlocks 1 0 ((2 * Real.pi * I : ℂ) • aux_decl_370 M v) 1 : AuxNs196 g ℂ) *
  fromBlocks (aux_sym_5487 M v)⁻¹ 0 0 (aux_sym_5487 M v)ᵀ
def aux_sym_7814 (p : aux_sym_6959 g) (v : complexDef_360 g) : complexDef_360 g := aux_sym_1184 ((aux_sym_5487 M v)⁻¹ * sym (Pi.single p 1) * (aux_sym_5487 M v)⁻¹ᵀ)
def aux_sym_6141 (v : complexDef_360 g) : Matrix (aux_sym_6959 g) (aux_sym_6959 g) ℂ := of fun p k => (aux_sym_7814 M p v + fderiv ℂ (aux_sym_18 M) v (aux_sym_7814 M p v)) k
def aux_sym_10534 (v : complexDef_360 g) (i : Fin g) (u : aux_sym_2711 g) : ℂ := (u ᵥ* (aux_sym_5487 M v)⁻¹) i
abbrev aux_sym_3759 (g M : ℕ) := aux_sym_6119 g M ⊕ aux_sym_6119 g M × Fin g ⊕ (Option (Fin g) × Option (Fin g)) × aux_sym_6119 g M
def aux_sym_4184 : aux_sym_3759 g M → complexDef_360 g → ℂ
  | .inl c => fun v => aux_sym_3296 M c 1 v / aux_sym_8380 M v
  | .inr (.inl (c, i)) => fun v => aux_sym_3296 M c (aux_sym_10534 M v i) v / aux_sym_8380 M v
  | .inr (.inr (k, c)) => fun v => aux_sym_8380 M v / aux_sym_4578 M (aux_sym_2758 k.1 + aux_sym_2758 k.2) (fun i => c i) 1 v
def aux_sym_2416 (v : complexDef_360 g) (i j : Fin g) (u : aux_sym_2711 g) : ℂ := aux_sym_10534 M v i u * aux_sym_10534 M v j u - aux_sym_260 M v i j
def aux_sym_9490 (v : complexDef_360 g) (i j k : Fin g) (u : aux_sym_2711 g) : ℂ := aux_sym_10534 M v i u * aux_sym_10534 M v j u * aux_sym_10534 M v k u -
  (aux_sym_260 M v i j * aux_sym_10534 M v k u + aux_sym_260 M v i k * aux_sym_10534 M v j u + aux_sym_260 M v j k * aux_sym_10534 M v i u)
def aux_sym_4648 (v : complexDef_360 g) (i j k l : Fin g) (u : aux_sym_2711 g) : ℂ := aux_sym_2416 M v i j u * aux_sym_2416 M v k l u -
  (aux_sym_260 M v i k * aux_sym_2416 M v j l u + aux_sym_260 M v i l * aux_sym_2416 M v j k u + aux_sym_260 M v j k * aux_sym_2416 M v i l u + aux_sym_260 M v j l * aux_sym_2416 M v i k u) -
  (aux_sym_260 M v i k * aux_sym_260 M v j l + aux_sym_260 M v i l * aux_sym_260 M v j k)
def aux_sym_5128 (g M : ℕ) : Prop := aux_sym_8248 3 (g + 8) ≤ M ∧ 4 ∣ M

def convexComplexExpDef : Prop := ∀ g, (∀ z : ℂ, AuxNs790 fun _ : aux_sym_2711 g => z) ∧ (∀ w : aux_sym_2711 g, AuxNs790 (fun u => u ⬝ᵥ w) ∧ AuxNs790 fun u => exp (u ⬝ᵥ w)) ∧
  (∀ F F' : aux_sym_2711 g → ℂ, AuxNs790 F → AuxNs790 F' → AuxNs790 (F + F') ∧ AuxNs790 (F * F')) ∧ aux_sym_6687 g ⊆ aux_sym_7103 g ∧ IsOpen (aux_sym_6687 g) ∧ Convex ℝ (aux_sym_6687 g) ∧
  (∀ Λ (a b : Fin g → ℝ), 0 < Λ → AuxNs1027 (aux_sym_10448 Λ a b)) ∧ ∀ M (c : aux_sym_6119 g M) (v : complexDef_360 g), AuxNs1027 (aux_sym_3296 M c) ∧
    aux_sym_3296 M c 1 v = aux_sym_9136 M (sym v) c ∧ ∀ j, aux_sym_3296 M c (fun u => u j) v = aux_sym_10000 (sym v) (fun i => ((c i : ℕ) : ℂ) / M) j
def auxDef_3595 : Prop := ∀ g M (k : Fin g → ℤ) (c : aux_sym_6975 g → ℕ), 0 < M → 2 ∣ M → ∃ z : aux_sym_6119 g M → ℂ,
  (∀ d, z d ≠ 0 → ∀ i, (d i : ℕ) % 2 = c i % 2) ∧ ∀ F, AuxNs790 F → ∀ v ∈ aux_sym_7103 g, aux_sym_4578 M k c F v = ∑ d, z d * aux_sym_3296 M d F v
def aux_sym_3994 (z u : aux_sym_2711 g) : ℂ := exp (u ⬝ᵥ z)
def complexSumDef_34 : Prop := ∀ g M (c : Fin 4 → aux_sym_6119 g M), 0 < M → 2 ∣ M → (∀ i, 2 ∣ ∑ r, (c r i : ℕ)) → ∃ z : (Fin 4 → aux_sym_6119 g M) → ℂ,
  ∀ v ∈ aux_sym_7103 g, ∀ s t : aux_sym_2711 g, aux_sym_3296 M (c 0) (aux_sym_3994 s) v * aux_sym_3296 M (c 1) (aux_sym_3994 t) v * aux_sym_3296 M (c 2) 1 v * aux_sym_3296 M (c 3) 1 v =
    ∑ d, z d * (aux_sym_3296 M (d 0) (aux_sym_3994 ((1 / 2 : ℂ) • (s + t))) v * aux_sym_3296 M (d 1) (aux_sym_3994 ((1 / 2 : ℂ) • (s + t))) v *
      (aux_sym_3296 M (d 2) (aux_sym_3994 ((1 / 2 : ℂ) • (s - t))) v * aux_sym_3296 M (d 3) (aux_sym_3994 ((1 / 2 : ℂ) • (s - t))) v))
def TM : Prop := ∀ g (w w' : complexDef_360 g → ℝ) (f f' : complexDef_360 g → ℂ), (∀ z : ℂ, aux_sym_2464 (fun _ : complexDef_360 g => ‖z‖) fun _ => z) ∧
  (∀ i j, aux_sym_2464 (fun v : complexDef_360 g => 3 * aux_sym_6 g ^ 2 * aux_sym_6666 v j j ^ 2) fun v => sym v i j) ∧ (aux_sym_2464 w f → ((∀ v ∈ aux_sym_6687 g, w v ≤ w' v) → aux_sym_2464 w' f) ∧
    (Set.EqOn f f' (aux_sym_6687 g) → aux_sym_2464 w f') ∧ (aux_sym_2464 w' f' → aux_sym_2464 (w + w') (f + f') ∧ aux_sym_2464 (2 * (w * w')) (f * f')) ∧
    ((∀ v ∈ aux_sym_6687 g, w v ≤ 1 / 2) → aux_sym_2464 2 (fun v => (1 + f v)⁻¹) ∧ aux_sym_2464 (2 * w) fun v => log (1 + f v))) ∧
  ∀ D : complexDef_360 g → aux_sym_3628 g, (∀ i j, aux_sym_2464 (fun _ => 1 / (aux_sym_6 g : ℝ)) fun v => D v i j) →
    (∀ v ∈ aux_sym_6687 g, (1 + D v).det ≠ 0) ∧ ∀ i j, aux_sym_2464 2 fun v => (1 + D v)⁻¹ i j
def auxDef_12116 : Prop := ∀ g Λ (a b : Fin g → ℝ) (l : List (Fin g)), aux_sym_8248 2 (g + 8) ≤ Λ → (∀ j, |a j| ≤ 3) → l.length ≤ 2 →
  aux_sym_2464 (fun v => (l.map fun j => (aux_sym_6666 v j j ^ 2)⁻¹).prod / Λ) fun v => aux_sym_10448 Λ a b (fun u => (l.map fun j => u j - a j).prod) v /
    ex ((fun j => (a j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (a j : ℂ)) / 2 + ∑ j, (a j : ℂ) * b j) - if l = [] then 1 else 0
def auxDef_13114 : Prop := ∀ g M, aux_sym_5128 g M → (∀ p, aux_sym_2464 (fun _ => 1 / (aux_sym_6 g : ℝ) ^ 4) fun v : complexDef_360 g => aux_sym_18 M v p) ∧
  (∀ i j, aux_sym_2464 (fun _ => 4) fun v : complexDef_360 g => (aux_sym_4202 M v * (fromBlocks 1 (-sym (v + aux_sym_18 M v)) 0 1 : AuxNs196 g ℂ)) i j) ∧ ∀ v ∈ aux_sym_6687 g,
    (∀ i j c, aux_sym_4578 M (aux_sym_2758 i + aux_sym_2758 j) c 1 v ≠ 0) ∧ (aux_sym_5487 M v).det ≠ 0 ∧ (aux_sym_6141 M v).det ≠ 0 ∧
    (∀ p, ex (v p + aux_sym_18 M v p) = aux_sym_4578 M (aux_sym_2758 (some p.1.1) + aux_sym_2758 (some p.1.2)) 0 1 v * aux_sym_8380 M v /
      (aux_sym_4578 M (aux_sym_2758 (some p.1.1)) 0 1 v * aux_sym_4578 M (aux_sym_2758 (some p.1.2)) 0 1 v))
def auxDef_766 : Prop := convexComplexExpDef → TM → auxDef_12116 → auxDef_13114
def aux_sym_8091 : Prop := ∀ g M, aux_sym_5128 g M → ∀ (c : aux_sym_6119 g M) i j k l, aux_sym_360 (aux_sym_4184 M) 90 (fun v => aux_sym_3296 M c (aux_sym_2416 M v i j) v / aux_sym_8380 M v) ∧
  aux_sym_360 (aux_sym_4184 M) 90 (fun v => aux_sym_3296 M c (aux_sym_9490 M v i j k) v / aux_sym_8380 M v) ∧ aux_sym_360 (aux_sym_4184 M) 90 fun v => aux_sym_3296 M c (aux_sym_4648 M v i j k l) v / aux_sym_8380 M v
def auxDef_13557 : Prop := convexComplexExpDef → auxDef_3595 → complexSumDef_34 → auxDef_13114 → aux_sym_8091
def auxDef_13631 : Prop := ∀ g M, aux_sym_5128 g M → (∀ a, AnalyticOnNhd ℂ (aux_sym_4184 M a) (aux_sym_6687 g)) ∧ ∀ p : aux_sym_6959 g,
  (∀ a, aux_sym_360 (aux_sym_4184 M) 200 fun v => fderiv ℂ (aux_sym_4184 M a) v (aux_sym_7814 M p v)) ∧ (∀ k, aux_sym_360 (aux_sym_4184 M) 200 fun v => aux_sym_6141 M v p k) ∧
  ∃ Ω : complexDef_360 g → AuxNs196 g ℂ, (∀ i j, aux_sym_360 (aux_sym_4184 M) 200 fun v => Ω v i j) ∧
    ∀ v ∈ aux_sym_6687 g, ∀ i j, fderiv ℂ (fun u => aux_sym_4202 M u i j) v (aux_sym_7814 M p v) = (aux_sym_4202 M v * Ω v) i j
def auxDef_9676 : Prop := convexComplexExpDef → auxDef_3595 → auxDef_13114 → aux_sym_8091 → auxDef_13631
def mvpolyComplexOptionDef_5 : Prop := ∀ g M b, aux_sym_8606 g M b → ∀ f f' : complexDef_360 g → ℂ, aux_sym_360 (aux_sym_4184 M) b f → aux_sym_360 (aux_sym_4184 M) b f' → (∀ v ∈ aux_sym_6687 g, f' v ≠ 0) →
  ∃ P : MvPolynomial (Option (aux_sym_6959 g)) ℂ, P ≠ 0 ∧ P.totalDegree ≤ E 1 b ∧
    ∀ v ∈ aux_sym_6687 g, MvPolynomial.eval (fun o => o.elim (f v / f' v) fun p => ex (v p + aux_sym_18 M v p)) P = 0
def auxDef_7434 : Prop := convexComplexExpDef → auxDef_3595 → auxDef_13114 → mvpolyComplexOptionDef_5
def auxDef_2619 : Prop := convexComplexExpDef → auxDef_13114 → auxDef_13631 → mvpolyComplexOptionDef_5 → auxDef_11985

end aux_sym_3620.P
