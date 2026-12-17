import Proofs.IntermediateField.IntermediateFieldMatrixDet17
import Proofs.IntermediateField.IntermediateFieldMatrixDet19

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs3532
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_6058 aux_sym_3395)

def intermediateFieldComplexDef_9 {p : ℕ} (v : aux_sym_360 p) (K : IntermediateField ℚ ℂ) : Prop := ∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1
structure AuxNs4472 {T : aux_sym_6157} {D : AuxStruct54} (o : AuxNs895 T D) (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (p : ℕ) (δ : T.G) (x : T.X) : Prop where
  aux_sym_1573 : AuxStruct77 m V p
  aux_sym_4369 : ∀ (M : ℕ) A, M.Coprime p → A ≤ m.Γ → (∀ g, ∀ γ ∈ D.aux_sym_5807 M, o.mat g = aux_sym_3395 γ.1 → g ∈ A) → m.aux_sym_9612 V A
  iso : ∀ (d : ℕ) g, d.Coprime p → aux_sym_10430 D D d (o.mat g) → m.AuxNs199 V m g
  aux_sym_2926 : ∀ (g : T.G) y, m.aux_sym_3628 V y → ∃ s : ℂˣ, m.aux_sym_3628 V (s • g • y)
  aux_sym_1028 : ∃ s Φ I τ, aux_sym_10325 m V p s δ Φ x I τ
  aux_sym_9054 : ∃ Δ : Subgroup T.G, (∀ g ∈ Δ, ∃ d : ℕ, d.Coprime p ∧ aux_sym_10430 D D d (o.mat g) ∧ Eqv d 3 (o.mat g) 1) ∧ aux_sym_10647 m V Δ x
def auxDef_11751 (S : aux_sym_10109) (P : ∀ (D : AuxStruct54) (_ : aux_sym_5898 D.n) (T : aux_sym_6157), AuxNs895 T D → T.aux_sym_6412 → T.X → Prop) : Prop :=
  ∀ D 𝔱 T o m x, aux_sym_6058 D (AuxNs895.pr o x) 𝔱 → Is o 1 (S.C D) 3 m → m.AuxNs243 aux_sym_4014 x → P D 𝔱 T o m x
def auxDef_1078 (S : aux_sym_10109) : Prop := auxDef_11751 S fun D 𝔱 _ o m x => ∀ m₀ : ℕ, 0 < m₀ → ∃ (r N : ℕ) (K : IntermediateField ℚ ℂ), r.Prime ∧
  ¬ r ∣ 3 * m₀ ∧ 0 < N ∧ FiniteDimensional ℚ K ∧ ∀ p, p.Prime → ¬ p ∣ N → ∀ v : aux_sym_360 p, (∀ M ∈ AuxNs6498.auxDef_501 D.n p, AuxNs6498.AuxNs4222 v (S.C D) M 0) ∧
    (intermediateFieldComplexDef_9 v K → ∃ δ, AuxNs6498.CoprimeStruct2 v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) ∧ AuxNs4472 o m v.V p δ x)
def intermediateFieldIdealPrimeDef_3 (S : aux_sym_10109) : Prop := auxDef_11751 S fun D 𝔱 _ o m x => ∀ (N : ℕ) (K₁ : IntermediateField ℚ ℂ), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : AuxNs6498.AuxNs38) (l : ℕ) (H : aux_sym_7836.AuxNs4060 s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : IntermediateField ℚ ℂ)
    (𝒢 : Set (AuxNs6498.DerivationMatrixDetStruct (S.C D) s K N₀)), s.L = H.L ∧ aux_sym_5566.Std H ∧ (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ 0 < N₀ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧
    AuxNs6498.AuxNs1678 (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : aux_sym_360 p, intermediateFieldComplexDef_9 v K → ∀ r m₀ δ,
      AuxNs6498.CoprimeStruct2 v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) → AuxNs4472 o m v.V p δ x → IsAdicComplete (Ideal.span {(p : v.V)}) v.V →
        ∃ 𝒜 Φ, AuxNs6498.IntermediateFieldMatrixDetStruct v (S.C D) s H 𝒜 Φ 𝒢 (o.pr x) (o.mat δ)
def auxDef_9461 (S : aux_sym_10109) : Prop := ∀ D c 𝔱 T (o : AuxNs895 T D) m, aux_sym_6058 D c 𝔱 → Is o 1 (S.C D) 3 m → ∃ x, o.pr x = c ∧ m.AuxNs243 aux_sym_4014 x

theorem aux_lem_5485 (D : AuxStruct54) : aux_sym_10430 D D 1 1 := by
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  exact ⟨one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by
    simp only [one_apply]; split_ifs <;> simp⟩

theorem aux_lem_19548 (S : aux_sym_10109) (aux_sym_7086 : auxDef_13342) (rat : auxDef_9461 S) (sp : auxDef_1078 S) (cr : intermediateFieldIdealPrimeDef_3 S) : AuxNs6498.intermediateFieldIdealPrimeDef S := fun D c 𝔱 b m₀ h₀ => by
  obtain ⟨T, o, h⟩ := aux_sym_7086 D 1 (fun _ => D) (fun _ => S.C D) (fun _ => 1) (fun _ => 3) one_pos
    fun _ => ⟨⟨1, aux_lem_5485 D⟩, three_pos, dvd_rfl⟩
  obtain ⟨m, hm⟩ := h 0
  obtain ⟨x, rfl, hx⟩ := rat D c 𝔱 T o m b hm
  obtain ⟨r, N, K₁, r1, r2, n0, fd, h1⟩ := sp D 𝔱 T o m x b hm hx m₀ h₀
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7, h2⟩ := cr D 𝔱 T o m x b hm hx (3 * m₀ * r * N) K₁
    (by have := r1.pos; positivity) fd
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, a1, a2, a3, r1, r2, aux_sym_6438, (dvd_mul_right _ N).trans aux_sym_6135, a7, fun p hp n v => ?_⟩
  have h1 := h1 p hp.out (fun e => n ((e.mul_left _).trans aux_sym_6135)) v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, aux_sym_8248⟩ := h1.2 fun a ha => k a (aux_sym_1912 ha)
  exact ⟨_, s2, h2 p n v k r m₀ δ s2 aux_sym_8248⟩

end aux_sym_6671.AuxNs3532
