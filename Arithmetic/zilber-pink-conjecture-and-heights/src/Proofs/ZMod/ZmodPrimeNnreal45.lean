module

public import Proofs.ZMod.ZmodPrimeNnreal47
public import Proofs.Measure.MeasurableMeasureIntegralEqZero7
public import Proofs.Prime.PrimeNnrealFinset6
public import Proofs.Topology.ZmodPrimeFilter22
public import Proofs.Measure.MeasureZmodFilterLe30
public import Proofs.Measure.MeasureZmodPrimeEq66
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Topology.FilterContinuousDistMem2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.AuxNs4172
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

def auxDef_363 {σ : Type} [DecidableEq σ] {m : ℕ} (i j : σ) (hij : i ≠ j) (s : ZMod m) :
    (σ → ZMod m) ≃ (σ → ZMod m) where
  toFun f := Function.update f i (f i + s * f j)
  invFun f := Function.update f i (f i - s * f j)
  left_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update, hij.symm]
    · simp [Function.update, h]
  right_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update, hij.symm]
    · simp [Function.update, h]

theorem eq_of_zmod_lem_142 {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → aux_sym_1797 → ZMod m) {i j : σ} (hij : i ≠ j)
    (s : ZMod m) : (fun ω α => zmodDef_11 E i j s α ω) = fun ω => auxDef_363 i j hij s fun α => E α ω := by
  funext ω α
  by_cases hα : α = i
  · subst hα; simp [zmodDef_11, auxDef_363, Function.update]
  · simp [zmodDef_11, auxDef_363, Function.update, hα]

theorem aux_lem_15142 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → aux_sym_1797 → ZMod m}
    (hE : AuxNs2909 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (s : ZMod m) :
    AuxNs2909 fun ω α => zmodDef_11 E i j s α ω := by
  rw [eq_of_zmod_lem_142 E hij s]
  exact aux_sym_1069.aux_lem_17925 hE (auxDef_363 i j hij s)

theorem of_zmod_lem_72 {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → aux_sym_1797 → ZMod m) {i j : σ} (hij : i ≠ j)
    (s : ZMod m) : auxDef_10189 (fun ω α => zmodDef_11 E i j s α ω) (fun ω α => E α ω) := by
  rw [eq_of_zmod_lem_142 E hij s]
  exact aux_sym_1069.aux_lem_24822 (fun ω α => E α ω) (auxDef_363 i j hij s)

theorem aux_eq_lem_2849 {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ}
    (h : auxDef_10189 Z Z') (h' : auxDef_10189 Z' Z) : aux_sym_9505 W Z = aux_sym_9505 W Z' := aux_eq_lem_12077 h h'

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D)

open Classical in
theorem of_zmod_nnreal_lem_54 (N : Finset (OnePoint (ZMod p))) {v : OnePoint (ZMod p)} (aux_sym_6589 : v ∉ N)
    (z : OnePoint (ZMod p) → W.M.F) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : aux_sym_1797 → Γ₁} {R : aux_sym_1797 → Γ} {Z₀ : aux_sym_1797 → Θ}
    (hT : Loc T) (h_step_16104 : AuxNs2909 R) (hi : Indep Z₀ R) (hfix : ∀ w ∈ N, aux_sym_34 Z₀ (z w)) (h_step_37116 : auxDef_10189 T Z₀) (t : ℝ≥0)
    (r : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p (insert v N) (Function.update z v (t • aux_sym_9505 W (aux_sym_352 T R))) r) ^ 2 =
      aux_sym_2804 (aux_sym_312 p (insert v N) (Function.update z v (t • aux_sym_9505 W T)) r) ^ 2 + (t : ℝ) ^ 2 * H R := by
  have hTR : Indep T R := hi.mono h_step_37116 (aux_sym_1069.aux_lem_22342 R)
  have hF : t • aux_sym_9505 W (aux_sym_352 T R) = t • aux_sym_9505 W T ⊞₂ t • aux_sym_9505 W R := by
    rw [(aux_sym_9780 hTR).1, AuxNs3948.aux_sym_7451]
  rw [hF]
  let ρ := aux_sym_138 (K := aux_sym_7932 p) p
  have hlift : ∀ u : W.M.F, (fun w => Function.update (Function.extend ρ z 0) (ρ v) u (ρ w)) =
      Function.update z v u := by
    intro u; funext w
    by_cases hw : w = v
    · subst hw; simp
    · rw [Function.update_of_ne hw, Function.update_of_ne (fun h => hw (ρ.injective h)),
        ρ.injective.extend_apply]
  have hconv : ∀ u : W.M.F, aux_sym_312 p (insert v N) (Function.update z v u) r =
      aux_sym_10283 p (insert (ρ v) (Finset.map ρ N)) (Function.update (Function.extend ρ z 0) (ρ v) u) (ρ r) := by
    intro u
    rw [← Finset.map_insert, AuxNs4096.AuxNs396.eq_of_zmod_finset_lem_2, hlift u]
  rw [hconv, hconv]
  have hw : ρ v ∉ Finset.map ρ N := by
    rw [Finset.mem_map' ρ]; exact aux_sym_6589
  have h_step_43676 : ∀ w ∈ Finset.map ρ N, aux_sym_34 Z₀ (Function.extend ρ z 0 w) := by
    intro w hw'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hw'
    rw [ρ.injective.extend_apply]
    exact hfix a ha
  exact of_prime_nnreal_lem_5 p (Finset.map ρ N) (Function.extend ρ z 0) hw hT h_step_16104 hi h_step_43676 h_step_37116 t (ρ r)

section AuxNs1832
variable {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0)

theorem of_zmod_option_lem_3 (hb : ∀ α, AuxNs5949 n (b α)) {E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 fun ω α => E α ω) (s : ℤ) :
    aux_sym_34 (fun ω α => E α ω) (zmodNnrealDef_33 S n b E none (some (.inr j)) s) := by
  have aux_sym_8036 : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := (Option.some_ne_none _).symm
  exact (Cone.aux_lem_11205 S hb (aux_lem_15142 hE aux_sym_8036 _)).mono (of_zmod_lem_72 E aux_sym_8036 _)

theorem of_zmod_option_lem_2 (hb : ∀ α, AuxNs5949 n (b α)) {E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 fun ω α => E α ω) {Θ : Type} {Z₀ : aux_sym_1797 → Θ} (h_step_26938 : auxDef_10189 (fun ω α => E α ω) Z₀)
    (w : OnePoint (ZMod p)) : aux_sym_34 Z₀ (auxDef_1360 (zmodNnrealDef_33 S n b E none (some (.inr j))) w) := by
  induction w using OnePoint.rec with
  | infty => simp only [auxDef_1360]; rw [OnePoint.elim_infty]; exact AuxNs423.aux_sym_10174 Z₀
  | coe a =>
    simp only [auxDef_1360]
    exact (of_zmod_option_lem_3 S j b hb hE _).mono h_step_26938

open Classical in
theorem of_zmod_nnreal_lem_20 (N : Finset (OnePoint (ZMod p))) {v : OnePoint (ZMod p)} (aux_sym_6589 : v ∉ N)
    (hb : ∀ α, AuxNs5949 n (b α)) {E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
    {Γ₁ Γ Θ : Type} [Fintype Γ] {T : aux_sym_1797 → Γ₁} {R : aux_sym_1797 → Γ} {Z₀ : aux_sym_1797 → Θ} (hT : Loc T) (h_step_16104 : AuxNs2909 R)
    (hi : Indep Z₀ R) (h_step_26938 : auxDef_10189 (fun ω α => E α ω) Z₀) (h_step_37116 : auxDef_10189 T Z₀) (t : ℝ≥0) (r : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p (insert v N) (Function.update (auxDef_1360 (zmodNnrealDef_33 S n b E none (some (.inr j)))) v
            (t • aux_sym_9505 W (aux_sym_352 T R))) r) ^ 2 =
      aux_sym_2804 (aux_sym_312 p (insert v N) (Function.update (auxDef_1360 (zmodNnrealDef_33 S n b E none (some (.inr j)))) v
        (t • aux_sym_9505 W T)) r) ^ 2 + (t : ℝ) ^ 2 * H R :=
  of_zmod_nnreal_lem_54 N aux_sym_6589 _ hT h_step_16104 hi (fun w _ => of_zmod_option_lem_2 S j b hb hE h_step_26938 w) h_step_37116 t r

end AuxNs1832

end aux_sym_9833.AuxNs4172
