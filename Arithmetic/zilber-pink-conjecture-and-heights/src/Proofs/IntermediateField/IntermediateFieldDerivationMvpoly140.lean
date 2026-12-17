import Proofs.IntermediateField.IntermediateFieldPowerSeriesLaurent
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly169

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs6498
open Matrix aux_sym_6671.aux_sym_4702

variable {p : ℕ} [Fact p.Prime] {v : aux_sym_360 p} {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {M : ℕ} (a : AuxStruct121 v C s M) (b : AuxStruct121 v C s 3)
  {B : Type} [CommRing B] (ι : a.R →+* B) (aux_sym_7508 : (B →+* v.V) → aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℚ → Prop) (g : Fin (C.r 3) → B)
def ringHomSubringDef_3 (f : Fin (C.r 3) → a.R) (r : a.R) : Prop := ∀ (F : Type) [Field F] [CharZero F] (z : a.R →+* F),
  IsAlgebraic (Subring.closure (z '' (Set.range f ∪ {c | ∀ i, a.d i c = 0}))) (z r)
def derivationIdealRingHomDef_5 (i : Fin (C.r 3)) (f : Fin (C.r 3) → b.R) : Prop := ∃ (e n : ℕ) (u : Fin n → B) (w : Fin n → aux_sym_5046 s.N b.R),
  ((∀ k r r', ringHomSubringDef_3 b f (w k r r')) ∧ ∀ j, ringHomSubringDef_3 b f (b.t j)) ∧
  (∀ x' ψ y β E E', aux_sym_7508 x' y β → a.aux_sym_7508 (x'.comp ι) y E → b.aux_sym_7508 ψ (aux_sym_79 β y) E' →
    ((p : ℂ) ^ e) • (E' * aux_decl_38 β) = (∑ k, x' (u k) • (w k).map ψ).map (fun z => (z : ℂ)) * E) ∧
  ∀ (A : Type) [CommRing A] (x' : B →+* A) (ψ : b.R →+* A), IsRegular (p : A) → IsHausdorff (Ideal.span {(p : A)}) A →
    (∀ l, x' (g l) = x' (g i) * ψ (f l)) → ∀ c, c = ∑ k, x' (u k) • (w k).map ψ → AuxNs6441 c ∧ auxDef_9587 s ((p : A) ^ e) c ∧
      ∀ d : Derivation ℤ A A, c.map d + c * ad s.L A (∑ j, d (x' (ι (a.t j))) • fun r => x' (ι (a.A j r))) =
        ad s.L A (∑ j, d (ψ (b.t j)) • fun r => ψ (b.A j r)) * c
def ringHomComplexDef_18 {T : aux_sym_6157} (o : AuxNs895 T D) (m : T.aux_sym_6412) (e : Fin (C.r 3) → m.κ) (f : Fin (C.r 3) → a.R) : Prop :=
  ∀ x' y β I τ (ϑ : B →+* AuxNs64.AuxNs30 T ℂ), aux_sym_7508 x' (o.pr y) (o.mat β) → AuxNs64.auxDef_1495 m v.V y I τ →
    (∀ r, MvPowerSeries.constantCoeff (ϑ r) = x' r) → (∀ j l, ϑ (ι (f j)) * τ (m.z (e l)) = ϑ (ι (f l)) * τ (m.z (e j))) →
    ∀ j l, ϑ (g j) * τ (T.ρ β⁻¹ (m.z (e l))) = ϑ (g l) * τ (T.ρ β⁻¹ (m.z (e j)))
variable (v C s) {l : ℕ} (H : aux_sym_7836.AuxNs4060 s.N l) (𝒜 : ∀ M, Set (AuxStruct121 v C s M))
structure AuxStruct302 {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (DerivationMatrixDetStruct C s K N)) (r m₀ : ℕ) (c : aux_sym_3583 D.n ℝ) (𝔱 : aux_sym_5898 D.n) {T : aux_sym_6157} (o : AuxNs895 T D)
    (m : T.aux_sym_6412) (e₀ : Fin (C.r 3) → m.κ) : Prop extends AuxStruct38 v C s H 𝒜 𝒢 r m₀ c 𝔱 where
  ring_hom_fld_7 : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, AuxStruct9 a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ aux_sym_7508 e g, AuxNs1361 a ι aux_sym_7508 g k e i 𝓗 ∧ ringHomComplexDef_18 a ι aux_sym_7508 g o m e₀ f ∧ ∀ b ∈ 𝒜 3, ∀ i' f', AuxStruct9 b i' f' → derivationIdealRingHomDef_5 a b ι aux_sym_7508 g i' f'
  aux_sym_4418 : ∀ a ∈ 𝒜 3, ∀ i f, AuxStruct9 a i f → ∀ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) ℤ), h.IsHomogeneous k →
    (∃ y, aux_sym_3254 v C (h.map (Int.castRingHom _)) y) → ¬ (p : a.R) ∣ MvPolynomial.aeval f h
  exp : ∀ a ∈ 𝒜 3, ∀ i f, AuxStruct9 a i f → ∀ x y E I τ, a.aux_sym_7508 x (o.pr y) E → AuxNs64.auxDef_1495 m v.V y I τ → ∃ Θ : a.R →+* AuxNs64.AuxNs30 T ℂ,
    (∀ r, AuxNs64.aux_sym_4592 v.V (Θ r) ∧ MvPowerSeries.constantCoeff (Θ r) = x r) ∧ ∀ j l, Θ (f j) * τ (m.z (e₀ l)) = Θ (f l) * τ (m.z (e₀ j))
variable {v C s H 𝒜} {Φ : ∀ {M} (a : AuxStruct121 v C s M), (a.R →+* a.R) → aux_sym_5046 s.N a.R}
theorem of_intermediate_field_complex_lem_5 {K : IntermediateField ℚ ℂ} {N : ℕ} {𝒢 : Set (DerivationMatrixDetStruct C s K N)} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {r m₀ e₀ c 𝔱 δ}
    (F : AuxStruct302 v C s H 𝒜 𝒢 r m₀ c 𝔱 o m e₀) (G : AuxStruct248 v C s H 𝒜 Φ c δ) : IntermediateFieldIdealRingHomStruct v C s H 𝒜 Φ 𝒢 r m₀ c 𝔱 δ :=
  { F.toAuxStruct38, G with
    phi := fun M a h => ⟨(F.dom M a h).1, (F.dom M a h).2, G.aux_sym_1870 M a h⟩
    sig := fun σ σ' M y y' u h1 h2 h3 a ha => by
      obtain ⟨b, hb, ι, ⟨c, hc, j, s1, s2⟩, h⟩ := F.aux_sym_7062 σ σ' M y y' u h1 h2 h3 a ha
      exact ⟨b, hb, ι, fun i => ⟨(congrArg ι (s1.1 i).1).symm.trans (s2.1 i).1,
        fun r => (congrArg ι ((s1.1 i).2 r)).symm.trans ((s2.1 i).2 r)⟩, G.iso M a ha b hb c hc ι j s1 s2, h⟩
    ring_hom_fld_3 := F.ring_hom_fld_7.imp fun _ h M j 𝓗 h1 a ha i f h2 => by
      obtain ⟨B, r, ι, aux_sym_7508, e, g, h, -, h'⟩ := h M j 𝓗 h1 a ha i f h2
      refine ⟨B, r, ι, aux_sym_7508, e, g, h, fun b hb i' f' h3 => ?_⟩
      obtain ⟨e, n, u, w, -, k⟩ := h' b hb i' f' h3
      exact ⟨e, n, u, w, k⟩ }

end aux_sym_6671.AuxNs6498
