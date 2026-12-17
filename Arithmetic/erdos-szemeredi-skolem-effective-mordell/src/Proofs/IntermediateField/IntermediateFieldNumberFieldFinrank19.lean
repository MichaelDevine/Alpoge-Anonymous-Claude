module
public import Proofs.NumberField.NumberFieldFinrankFinset4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.AuxNs2861
open Finset Real NumberField IsDedekindDomain Module aux_sym_5167.V.aux_sym_7037 Height aux_sym_4157
open scoped Pointwise Classical

def auxDef_10951 : Prop := ∀ (s : ℕ) (ε : ℝ), ε ≤ 1 → 1 ≤ ε * s → auxDef_9440 ε (1 / 2 ^ (50 * s))

def AuxNs6578 (ε κ₁ K₁ : ℝ) : Prop := ∀ {Ω₁ Ω₂ α β γ : Type}
  (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ),
  μ₁.sumDef_69 → μ₂.sumDef_69 →
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.aux_sym_10912 (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.aux_sym_10912 fun ω => lam ω = l) →
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.aux_sym_10912 (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.aux_sym_10912 fun ω => mu ω = l) →
  (μ₁.aux_decl_100 μ₂).auxDef_4843 W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.auxDef_13926 (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.auxDef_13926 (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.auxDef_13926 (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.auxDef_13926 (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) →
  (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1 ∨ ∃ Δ : ℕ, 1 ≤ Δ ∧
    κ₁ ≤ ((μ₁.aux_decl_100 μ₂).aux_decl_2 W).aux_sym_10912 (fun p => (Δ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) ∧
    μ₁.sumDef_7 (fun ω => |(X ω : ℝ)|) + μ₂.sumDef_7 (fun ω => |(Y ω : ℝ)|) ≤ K₁ * Δ

def AuxNs96 : Prop := ∀ (s : ℕ) (ε : ℝ), ε ≤ 1 → 1 ≤ ε * s →
  AuxNs6578 ε (1 / 2 ^ (16000 * s ^ 2)) (2 ^ (16000 * s ^ 2))

def AuxNs4645 : Prop := ∀ (s : ℕ) (η : ℝ), η ≤ 1 → 1 ≤ η * s → ∀ (K : Type) [Field K] [NumberField K] (A B C : Finset K)
  (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) →
  (aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C)).auxDef_13926 (fun ω => Quotient.mk (aux_decl_198 K) ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N

def numberFieldFinsetDef_7 : Prop := ∀ ε κ κ₁ K₁ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ₁ → 0 < K₁ → AuxNs6578 ε κ₁ K₁ →
  ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : AuxNs343 K), B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → σ.auxDef_8551 P A B C ε κ R₀ →
    ∀ q ∈ σ.finsetDef_9 P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.auxDef_8833 B C q Δ m K₁ κ₁

def numberFieldFinsetDef_16 : Prop := ∀ (t : ℕ) (ε κ : ℝ), 1 ≤ ε * t → 1 ≤ κ * t → auxDef_9440 ε κ →
  ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : AuxNs343 K), B.Nonempty → C.Nonempty →
    (0 : K) ∉ C → σ.auxDef_8551 P A B C ε κ R₀ → ∀ q ∈ σ.finsetDef_9 P C, ∀ (Δ : ℕ) (m : K → ℤ),
      σ.auxDef_8833 B C q Δ m t (1 / t) → 1 / 2 ^ 2 ^ (200 * t ^ 3) ≤ σ.auxDef_1209 B C q Δ R₀

def finrankDef : Prop := ∀ n u R₀ : ℕ, aux_sym_8097 3 (3 * 10 ^ 8 * (n + 1) ^ 2) ≤ u → 1 ≤ R₀ →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ u → ∀ (A B C : Finset K) (N : ℕ), A.Nonempty → B.Nonempty →
    C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
    2 ^ (u + 2) ^ 3 * (10 * R₀) ^ (10 * (n + 1)) ≤ N →
    (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) →
    (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) → AuxNs253 K (1 / u) u R₀

def auxDef_9008 : Prop := auxDef_10951 → AuxNs96 → AuxNs4645 → numberFieldFinsetDef_7 → numberFieldFinsetDef_16 → finrankDef

def numberFieldFinrankFinsetDef_6 : Prop := ∀ (r H : ℕ) (K : Type) [Field K] [NumberField K] (U : Finset K),
  finrank ℚ K ≤ r → (∀ x ∈ U, aux_decl_372 x ≤ H) → #U ≤ 2 ^ (10 * (r + 1) ^ 3 * (H + 1))

def finsetDef_387 : Prop := ∀ (e m : ℕ) (K : Type) [Field K] [CharZero K] (U : Fin m → Finset K) (R : ℕ),
  1 ≤ R → (∀ j, R ≤ #(U j)) → (#((Fintype.piFinset U).filter fun u => aux_sym_6190 e u) : ℝ) * R ≤
    (2 ^ (e + 2) ^ (m + 2) : ℕ) * #(Fintype.piFinset U)

def intermediateFieldNumberFieldFinrankDef_18 : Prop := ∀ (r : ℕ) (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K) (T : ℝ),
  finrank ℚ K ≤ r → 0 ≤ T → IntermediateField.adjoin ℚ (Set.range u) = ⊤ → (∀ j, aux_decl_372 (u j) ≤ T) →
    Real.log |(discr K : ℝ)| ≤ finrank ℚ K * (4 * r ^ 2 * T + 2 * r ^ 2)

def AuxNs220 (G : ℕ → ℕ) : Prop := ∀ (r k g : ℕ) (ε : ℝ), 3 * k + 2 ≤ g → r ≤ g → 3 ≤ ε * g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : K) (u : Fin k → K) (T : ℝ), 0 ≤ T → s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
    (∀ q ∉ S, aux_sym_61 q s = 0 ∧ ∀ j, aux_sym_61 q (u j) = 0) → aux_decl_372 s ≤ T → (∀ j, aux_decl_372 (u j) ≤ T) →
    ¬ aux_sym_6190 (G g) (fun o : Option (Fin k) => o.elim s u) →
      (∑ q ∈ S, ∑ j, (max 0 (aux_sym_61 q (u j - 1)) : ℝ) * aux_sym_4393 q) / finrank ℚ K ≤
        ∑ q ∈ S, aux_sym_4393 q + (4 * r ^ 2 + 1) * T + ε * ∑ j, aux_decl_372 (u j) + (2 * r ^ 2 + 2 * k + G g)

def auxDef_11445 : Prop := intermediateFieldNumberFieldFinrankDef_18 → ∀ G : ℕ → ℕ, numberFieldFinrankLogDef_67 G → AuxNs220 G

def numberFieldFinrankDef_114 (G : ℕ → ℕ) : Prop := ∀ u g : ℕ, 1 ≤ u → g = 2000 * u ^ 5 → g ≤ G g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ u → ¬ AuxNs253 K (1 / u) u (2 ^ (G g + 2) ^ g)

def auxDef_10275 : Prop := numberFieldFinrankFinsetDef_6 → finsetDef_387 → ∀ G, AuxNs220 G → numberFieldFinrankDef_114 G

def auxDef_51 : Prop := ∀ N₀ : ℕ → ℕ → ℕ, (∀ d n, 1 ≤ N₀ d n) → SumProductWithInternal N₀ →
  ManyFoldWithInternal fun h d n => (2 * N₀ d (h ^ 2 * (n + 1) - 1)) ^ h

def AuxNs6835 : Prop := (∀ j x y, x ≤ y → aux_sym_8097 j x ≤ aux_sym_8097 j y) ∧ (∀ j x, x ≤ aux_sym_8097 j x) ∧
  (∀ d n u g : ℕ, u = aux_sym_8097 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d) → g = 2000 * u ^ 5 →
    2 ^ (u + 2) ^ 3 * (10 * 2 ^ (aux_sym_8097 5 (10 ^ 8 * (g + 1) ^ 3) + 2) ^ g) ^ (10 * (n + 1)) ≤
      aux_sym_8097 9 (10 ^ 9 * (n + 1) ^ 2 + d)) ∧
  ∀ h d n : ℕ, 2 ≤ h → (2 * aux_sym_8097 9 (10 ^ 9 * (h ^ 2 * (n + 1) - 1 + 1) ^ 2 + d)) ^ h ≤
    aux_sym_8097 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

theorem aux_lem_28438 (left : finrankDef) (aux_sym_1155 : AuxNs6835) (telescope : auxDef_51)
    (none : numberFieldFinrankDef_114 fun g => aux_sym_8097 5 (10 ^ 8 * (g + 1) ^ 3)) : ThreeSetsInternal ∧ ManyTermsInternal := by
  obtain ⟨mono, self, three, many⟩ := aux_sym_1155
  have sp : ThreeSetsInternal := by
    intro d n F _ _ hF A B C N hA hB hC h_step_21031 h_step_30890 hAN hBN h_step_12645 hN
    by_contra h
    push Not at h
    obtain ⟨u, hu⟩ : ∃ u, u = aux_sym_8097 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d) := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = 2000 * u ^ 5 := ⟨_, rfl⟩
    have hd : 3 * 10 ^ 8 * (n + 1) ^ 2 + d ≤ u := hu ▸ self _ _
    have hn : 0 < (n + 1) ^ 2 := by positivity
    have hG : g ≤ aux_sym_8097 5 (10 ^ 8 * (g + 1) ^ 3) :=
      le_trans (by have := Nat.le_self_pow (n := 3) (by norm_num) (g + 1); omega) (self _ _)
    have hu' : aux_sym_8097 3 (3 * 10 ^ 8 * (n + 1) ^ 2) ≤ u := (mono 3 _ _ (Nat.le_add_right _ d)).trans hu.ge
    exact none u g (by omega) hg hG F (by omega)
      (left n u _ hu' Nat.one_le_two_pow F (by omega) A B C N hA hB hC h_step_21031 h_step_30890
        hAN hBN h_step_12645 ((three d n u g hu hg).trans hN) h.1 h.2)
  refine ⟨sp, fun h d n hh F _ _ hF A hA => (telescope _ (fun d n => ?_) sp h d n hh F hF A hA).trans ?_⟩
  · have hn : 0 < (n + 1) ^ 2 := by positivity
    exact le_trans (by omega) (self 9 (10 ^ 9 * (n + 1) ^ 2 + d))
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast many h d n hh) (le_max_of_le_left (Nat.cast_nonneg _))

end AuxNs3019.AuxNs6261.AuxNs2861
