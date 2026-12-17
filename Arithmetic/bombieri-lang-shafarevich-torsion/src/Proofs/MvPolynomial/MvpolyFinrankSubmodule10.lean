import Proofs.MvPolynomial.MvpolyComplexDeriv2
import Proofs.MvPolynomial.MvpolyRingHomAlgHom
import Proofs.MvPolynomial.MvpolyComplexAeval2

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.aux_sym_2857
open MvPolynomial Filter Topology AuxNs5946 aux_sym_10601.A
open Function (Injective Surjective Bijective)
abbrev aux_sym_3628 (N : ℕ) := Fin (N + 1) → ℂ
abbrev aux_sym_10649 (N M : ℕ) := Fin (N + 1) ⊕ Fin (M + 1) → ℂ
structure aux_sym_8618 {N d : ℕ} (f : AuxNs1847 ℂ N d) where
  (j M : ℕ)
  θ : AuxNs1847 ℂ M (d ^ j)
  B : Set (aux_sym_3628 M)
  H : AuxNs70 θ B
  Γ : Set (aux_sym_10649 N M)
  hyp : 1 ≤ j ∧ Std H ∧ auxDef_1054 Γ ∧ (∀ p ∈ Γ, Sum.elim (f.aux_sym_387^[j] (p ∘ .inl)) (θ.aux_sym_387 (p ∘ .inr)) ∈ Γ) ∧ (· ∘ Sum.inr) '' Γ = B ∧ dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1
section
variable {N d : ℕ} {f : AuxNs1847 ℂ N d} (G : aux_sym_8618 f)
def aux_sym_8618.X : Set (aux_sym_3628 N) := (· ∘ Sum.inl) '' G.Γ
def aux_sym_8618.aux_sym_9773 (Y : Set (aux_sym_3628 N)) (Z : Set (aux_sym_10649 N G.M)) : Prop := let S := (· ∘ Sum.inr) '' Z
  auxDef_1054 Z ∧ Z ⊆ G.Γ ∧ (· ∘ Sum.inl) '' Z = Y ∧ dim Y + dim G.B = dim S + dim G.X ∧ G.H.AuxNs219 S ∧ auxDef_7163 (⋃ k, G.θ.aux_sym_387^[k] '' S) G.B ∧
    ∃ 𝒜 : Set (AffineSubspace ℂ (V.V G.H × V.U G.H)), 𝒜.Countable ∧ (∀ E ∈ 𝒜, Module.finrank ℂ E.direction + 1 ≤ dim S) ∧ ∀ p, G.H.Φ p ∈ S → ∃ E ∈ 𝒜, p ∈ E
def aux_sym_8618.AuxStruct76 (Y : Set (aux_sym_3628 N)) (x : aux_sym_3628 N) : Prop := ∃ (σ : E (dim G.X) → aux_sym_3628 N) (l : E (dim G.X) → V.V G.H × V.U G.H) (L : Submodule ℂ (V.V G.H × V.U G.H)),
  AnalyticAt ℂ σ 0 ∧ AnalyticAt ℂ l 0 ∧ σ 0 = x ∧ Injective (fderiv ℂ σ 0) ∧ Surjective (fderiv ℂ l 0) ∧ (∀ᶠ w in 𝓝 0, Sum.elim (σ w) (G.H.Φ (l w)) ∈ G.Γ) ∧
    map σ (𝓝[{w | l w - l 0 ∈ L}] 0) = 𝓝[Y] x ∧ aux_decl_207 Y x = fderiv ℂ σ 0 '' {v | fderiv ℂ l 0 v ∈ L}
end
def auxDef_8161 (P : ∀ {N d : ℕ}, AuxNs1847 ℂ N d → Set (aux_sym_3628 N) → Prop) : Prop := ∀ N d (f : AuxNs1847 ℂ N d) Y, 2 ≤ d → AuxNs4790 Y → P f Y
def evalDef_29 : Prop := ∀ A, auxDef_8161 fun f Y => complexDef_386 A f Y → ∃ G : aux_sym_8618 f, ∀ g, (∃ p ∈ G.Γ, eval p g ≠ 0) → ∃ n Z, G.aux_sym_9773 (f.aux_sym_387^[n] '' Y) Z ∧ ∃ p ∈ Z, eval p g ≠ 0
def auxDef_1941 : Prop := ∀ H, (∀ A n, W.auxDef_2880 H (W.auxDef_168 A) n) → W.auxDef_12987 H → W.auxDef_6783 H → evalDef_29
def auxDef_6595 : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (aux_sym_360 ι)) k, aux_sym_384 p k → ∃ w ∉ p, ∀ x ∈ aux_sym_1908 p, eval x w ≠ 0 → ∃ γ : E k → ι → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = x ∧
  Injective (fderiv ℂ γ 0) ∧ map γ (𝓝 0) = 𝓝[aux_sym_1908 p] x ∧ ∀ v, v ∈ Set.range (fderiv ℂ γ 0) ↔ ∀ P ∈ p, ∑ i, eval x (pderiv i P) * v i = 0
def auxDef_11580 : Prop := auxDef_8161 fun f Y => (∀ n, AuxNs4790 (f.aux_sym_387^[n] '' Y) ∧ dim (f.aux_sym_387^[n] '' Y) = dim Y ∧ ∃ w, (∃ y ∈ Y, eval y w ≠ 0) ∧ ∀ x ∈ Y, eval x w ≠ 0 →
    Bijective (fderiv ℂ f.aux_sym_387^[n] x) → fderiv ℂ f.aux_sym_387^[n] x '' aux_decl_207 Y x = aux_decl_207 (f.aux_sym_387^[n] '' Y) (f.aux_sym_387^[n] x)) ∧
  (∀ Y', AuxNs4790 Y' → Y ⊆ Y' → dim Y' ≤ dim Y → Y = Y') ∧ ∀ x ∈ Y, ∀ O ∈ 𝓝[Y] x, auxDef_7163 O Y
def complexDerivDef_35 : Prop := auxDef_8161 fun f Y => ∀ x ∈ f.complexDerivDef_18 Y, x ≠ 0 → (∀ k, Bijective (fderiv ℂ f.aux_sym_387^[k] x)) ∧ ∃ a, ∃ π > 0, ∀ b ≥ a, ∀ k, ∃ c : ℂ, c ≠ 0 ∧
  f.aux_sym_387^[b + π * k] x = c • f.aux_sym_387^[b] x ∧ fderiv ℂ f.aux_sym_387^[b + π * k] x '' aux_decl_207 Y x = fderiv ℂ f.aux_sym_387^[b] x '' aux_decl_207 Y x
def auxDef_11976 : Prop := ∀ N d (f : AuxNs1847 ℂ N d) (G : aux_sym_8618 f), 2 ≤ d → ∃ g, (∃ p ∈ G.Γ, eval p g ≠ 0) ∧ ∀ Y Z, G.aux_sym_9773 Y Z → (∃ p ∈ Z, eval p g ≠ 0) →
  ∃ w, (∃ y ∈ Y, eval y w ≠ 0) ∧ ∀ x ∈ Y, eval x w ≠ 0 → G.AuxStruct76 Y x
def aux_sym_7009 : Prop := ∀ N M k (Γ : Set (aux_sym_10649 N M)) (γ : ℕ → E k → aux_sym_3628 N) (η : ℕ → E k → aux_sym_3628 M) x, auxDef_1054 Γ → dim Γ = k + 1 →
  (∀ i, AnalyticAt ℂ (γ i) 0 ∧ AnalyticAt ℂ (η i) 0 ∧ γ i 0 = x ∧ Injective (fderiv ℂ (γ i) 0) ∧ ∀ᶠ w in 𝓝 0, Sum.elim (γ i w) (η i w) ∈ Γ) →
    ∃ i i', i < i' ∧ ∃ h : E k → E k, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ ∀ᶠ w in 𝓝 0, γ i' w = γ i (h w) ∧ ∃ c : ℂ, η i' w = c • η i (h w)
def auxDef_11421 : Prop := auxDef_8161 fun f Y => ∀ (G : aux_sym_8618 f) x, x ∈ Y → G.AuxStruct76 Y x → x ∈ f.complexDerivDef_18 Y → f.AuxStruct28 Y
def AuxNs5791 : Prop := auxDef_8161 fun f Y => auxDef_7163 (f.complexDerivDef_18 Y) Y → (∀ n, ∃ x ∈ Y, Bijective (fderiv ℂ f.aux_sym_387^[n] x)) ∧ auxDef_7163 f.aux_decl_996 Y ∧
  ∀ n, auxDef_7163 (f.complexDerivDef_18 (f.aux_sym_387^[n] '' Y)) (f.aux_sym_387^[n] '' Y)
def complexDerivDef_7 : Prop := auxDef_8161 fun f Y => f.AuxStruct28 Y → (∀ n, ∃ x ∈ Y, Bijective (fderiv ℂ f.aux_sym_387^[n] x)) → auxDef_7163 (f.complexDerivDef_18 Y) Y
def complexDef_474 : Prop := auxDef_4582 fun {_ _ θ _} H => Std H → ∀ S, H.AuxNs219 S → ∀ m > 0, ∀ c : ℂ, H.φ ^ m = c • 1 → θ.AuxStruct28 S
def auxDef_5875 : Prop := auxDef_8161 fun f Y => ∀ (G : aux_sym_8618 f) Z, G.aux_sym_9773 Y Z → G.θ.AuxStruct28 ((· ∘ Sum.inr) '' Z) → f.AuxStruct28 Y

theorem aux_lem_18508 {N d n : ℕ} {f : AuxNs1847 ℂ N d} {Y} (h : f.AuxStruct28 (f.aux_sym_387^[n] '' Y)) : f.AuxStruct28 Y :=
  let ⟨a, b, l, e⟩ := h
  ⟨a + n, b + n, by omega, by simpa only [Function.iterate_add, Set.image_comp] using e⟩
theorem aux_decl_484 (ex : complexDef_108) (aux_sym_10448 : P.complexDef_430) (aux_sym_8806 : evalDef_29) (pu : auxDef_11580) (ch : auxDef_11976) (en : auxDef_11421) (aux_sym_9054 : AuxNs5791) (aux_sym_6869 : complexDerivDef_7) : complexDerivDef_36 := by
  refine fun N d f hd Y y => ⟨fun h => ?_, fun h => aux_sym_6869 N d f Y hd y h.1 h.2⟩
  obtain ⟨b, p, q⟩ := aux_sym_9054 N d f Y hd y h
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, hG⟩ := aux_sym_8806 A N d f Y hd y (aux_sym_10448 A N d f Y hd y p)
  obtain ⟨g, aux_sym_6713, hg⟩ := ch N d f G hd
  obtain ⟨n, Z, o, z⟩ := hG g aux_sym_6713
  obtain ⟨w, ⟨u, h_step_16412, u0⟩, hw⟩ := hg _ Z o z
  refine ⟨aux_lem_18508 (n := n) (by_contra fun t => u0 (q n w (fun x hx => by_contra fun k => t ?_) u h_step_16412)), b⟩
  exact en N d f _ hd ((pu N d f Y hd y).1 n).1 G x hx.2 (hw x hx.2 k) hx.1
theorem aux_lem_299 (ex : complexDef_108) (aux_sym_10448 : P.complexDef_430) (aux_sym_8806 : evalDef_29) (pu : auxDef_11580) (sp : complexDef_474) (aux_sym_4002 : auxDef_5875) : AuxNs6074 := by
  intro N d f hd Y y p
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, hG⟩ := aux_sym_8806 A N d f Y hd y (aux_sym_10448 A N d f Y hd y p)
  obtain ⟨j, st, bi, aux_sym_4428, on, aux_sym_3558⟩ := G.hyp
  obtain ⟨n, Z, o, -⟩ := hG 1 (bi.1.2.1.imp fun _ h => ⟨h, by simp⟩)
  refine or_iff_not_imp_right.2 fun t => aux_lem_18508 (aux_sym_4002 N d f _ hd ((pu N d f Y hd y).1 n).1 G Z o (by_contra fun k => t ?_))
  exact ⟨n, G.j, G.M, G.θ, G.B, G.H, G.Γ, j, bi, aux_sym_4428, on, aux_sym_3558, o.2.2.1 ▸ Set.image_mono o.2.1,
    fun m hm c e => k (sp _ _ _ _ G.H (hd.trans (Nat.le_self_pow (by omega) d)) st _ o.2.2.2.2.1 m hm c e)⟩

end aux_sym_10601.aux_sym_2857
