import Proofs.MvPolynomial.MvpolyMatrixSubfield6
import Proofs.Derivation.DerivationMvpolyMatrixDefs2
import Proofs.IntermediateField.IntermediateFieldMatrixIdeal

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs3532
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs6498 aux_sym_6671.aux_sym_3000

def aux_sym_9993 {D : AuxStruct54} (C : D.AuxNs171) {T : aux_sym_6157} (o : AuxNs895 T D) (m : T.aux_sym_6412) (ε : m.κ ≃ Fin (C.r 3)) : Prop :=
  AuxStruct23.aux_sym_7418 D 3 (C.θ 3) T.k ∧ ∃ a : ℂ, ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = a * C.θ 3 y (ε i)
def auxDef_10180 (s : AuxNs38) {l : ℕ} (H : aux_sym_7836.AuxNs4060 s.N l) (μ : Fin l → ℤ) : Prop := s.L = H.L ∧ aux_sym_5566.Std H ∧ ∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)
structure CoprimeStruct {D : AuxStruct54} (C : D.AuxNs171) (𝔱 : aux_sym_5898 D.n) {T : aux_sym_6157} (o : AuxNs895 T D) (m : T.aux_sym_6412) (x : T.X) {p : ℕ} (v : aux_sym_360 p) (K : aux_sym_6424) (r m₀ : ℕ)
    (δ : T.G) : Prop where
  one : intermediateFieldComplexDef_9 v K
  aux_sym_8218 : aux_sym_2031 v
  aux_sym_1175 : r.Coprime p ∧ m₀.Coprime p
  aux_sym_9828 : CoprimeStruct2 v C r (3 * m₀) (o.pr x) 𝔱 (o.mat δ)
  aux_sym_1171 : AuxNs4472 o m v.V p δ x
  aux_sym_1952 : aux_sym_6570.aux_sym_4122 v C o m δ
def auxDef_4949 (S : aux_sym_10109) : Prop := auxDef_11751 S fun D 𝔱 _ o m x => ∀ ε, aux_sym_9993 (S.C D) o m ε → ∀ (N : ℕ) (K₁ : aux_sym_6424), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : AuxNs38) (l : ℕ) (H : aux_sym_7836.AuxNs4060 s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : aux_sym_6424) (𝒢 : Set (DerivationMatrixDetStruct (S.C D) s K N₀)), auxDef_10180 s H μ ∧ 0 < N₀ ∧
    N ∣ N₀ ∧ K₁ ≤ K ∧ AuxNs1678 (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ (v : aux_sym_360 p) r m₀ δ, CoprimeStruct (S.C D) 𝔱 o m x v K r m₀ δ →
      ∃ 𝒜, AuxStruct302 v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm
def auxDef_5472 (S : aux_sym_10109) : Prop := auxDef_11751 S fun D 𝔱 _ o m x => ∀ ε, aux_sym_9993 (S.C D) o m ε → ∀ (s : AuxNs38) l (H : aux_sym_7836.AuxNs4060 s.N l) μ N₀ K
  (𝒢 : Set (DerivationMatrixDetStruct (S.C D) s K N₀)), auxDef_10180 s H μ → 0 < N₀ → AuxNs1678 (S.C D) s 𝒢 → ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₁ →
    ∀ (v : aux_sym_360 p) r m₀ δ, CoprimeStruct (S.C D) 𝔱 o m x v K r m₀ δ → ∀ 𝒜, AuxStruct302 v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm →
      ∃ Φ, AuxStruct248 v (S.C D) s H 𝒜 Φ (o.pr x) (o.mat δ)

theorem aux_lem_17481 (S : aux_sym_10109) (all : auxDef_8567 S) (aux_sym_7086 : aux_sym_67.AuxNs3205) (rat : auxDef_9461 S) (sp : auxDef_1078 S) (aux_sym_1952 : aux_sym_6570.aux_sym_9228) (aux_sym_425 : auxDef_4949 S) (phi : auxDef_5472 S) :
    intermediateFieldPrimeComplexDef S := fun D c 𝔱 b m₀ h₀ => by
  obtain ⟨T, o, m, hm, wt, ε, a, ha⟩ := aux_sym_7086 D (S.C D) 3 three_pos dvd_rfl
  obtain ⟨x, rfl, hx⟩ := rat D c 𝔱 T o m b hm
  obtain ⟨r, N, K₁, r1, r2, n0, fd, h1⟩ := sp D 𝔱 T o m x b hm hx m₀ h₀
  obtain ⟨K₂, h_step_13498, N₂, aux_sym_6544, h3⟩ := aux_sym_1952 S all D _ 𝔱 3 T o m b three_pos dvd_rfl hm rfl
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, sh, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7, h2⟩ := aux_sym_425 D 𝔱 T o m x b hm hx ε ⟨wt, a, ha⟩ (3 * m₀ * r) (K₁ ⊔ K₂)
    (by have := r1.pos; positivity) inferInstance
  obtain ⟨N₁, n1, h4⟩ := phi D 𝔱 T o m x b hm hx ε ⟨wt, a, ha⟩ s l H μ N₀ K 𝒢 sh aux_sym_6438 a7
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, sh.1, sh.2.1, sh.2.2, r1, r2, aux_sym_6438, aux_sym_6135, a7, N * N₂ * (N₀ * N₁), by positivity, fun p hp n v => ?_⟩
  simp only [hp.out.dvd_mul, not_or] at n
  have h1 := h1 p hp.out n.1.1 v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, aux_sym_8248⟩ := h1.2 fun a ha => k a (aux_sym_1912 (le_sup_left (a := K₁) ha))
  refine ⟨_, s2, fun aux_sym_8218 => ?_⟩
  obtain ⟨j, A, e⟩ := s2.aux_sym_7902.2.2.1
  have g : CoprimeStruct (S.C D) 𝔱 o m x v K r m₀ δ := ⟨k, aux_sym_8218, ⟨(hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 ((d.mul_left _).trans aux_sym_6135)).symm,
    (hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 (((d.mul_left 3).mul_right _).trans aux_sym_6135)).symm⟩, s2, aux_sym_8248,
    h3 p hp.out n.1.2 v.V v.lt v.lt (fun a ha => k a (aux_sym_1912 (le_sup_right (a := K₁) ha))) δ ⟨s2.aux_sym_7902.1, s2.aux_sym_7902.2.1,
      ⟨j, of fun i i' => m₀ * A i i', e.trans (by ext; simp [mul_assoc])⟩, s2.aux_sym_7902.2.2.2⟩⟩
  obtain ⟨𝒜, F⟩ := h2 p n.2.1 v r m₀ δ g
  obtain ⟨Φ, G⟩ := h4 p n.2.2 v r m₀ δ g 𝒜 F
  exact ⟨𝒜, Φ, of_intermediate_field_complex_lem_5 F G⟩

end aux_sym_6671.AuxNs3532
