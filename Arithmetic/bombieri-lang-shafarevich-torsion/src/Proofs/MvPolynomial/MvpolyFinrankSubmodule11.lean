import Proofs.MvPolynomial.MvpolyFinrankSubmodule10

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.aux_sym_7528
open MvPolynomial Filter Topology AuxNs5946 aux_sym_10601.A aux_sym_10601.aux_sym_2857
open aux_sym_10601.V (aux_sym_5085 aux_sym_8204 AuxNs104 aux_sym_9152)
section
variable {K M d : ℕ} (h : AuxNs1847 ℂ K d) (g : AuxNs1847 ℂ M d) (β : Fin (M + 1) → Fin (K + 1))
def aux_sym_8606 (W : Set (aux_sym_3628 K)) : Prop := ∃ A, (∃ x ∈ W, eval x A ≠ 0) ∧ ∀ x ∈ W, eval x A ≠ 0 → x ∘ β ∈ g.aux_decl_996 → x ∈ aux_sym_5085 {x' ∈ W ∩ h.aux_decl_996 | x' ∘ β = x ∘ β}
variable {h}
def aux_sym_9930 (G : aux_sym_8618 h) (Z : Set (aux_sym_10649 K G.M)) : Prop := G.H.AuxNs219 ((· ∘ Sum.inr) '' Z) ∧ Maximal (fun Z' => auxDef_1054 Z' ∧ Z' ⊆ G.Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ (· ∘ Sum.inr) '' Z) Z
end
def auxDef_5044 (P : ∀ {K M d : ℕ}, AuxNs1847 ℂ K d → AuxNs1847 ℂ M d → (Fin (M + 1) → Fin (K + 1)) → Prop) : Prop :=
  ∀ K M d (h : AuxNs1847 ℂ K d) (g : AuxNs1847 ℂ M d) β, 2 ≤ d → (∀ x, h.aux_sym_387 x ∘ β = g.aux_sym_387 (x ∘ β)) → P h g β
def AuxNs2474 : Prop := auxDef_5044 fun h g β => ∀ W, AuxNs4790 W → auxDef_7163 h.aux_decl_996 W → aux_sym_8606 h g β W
def Cone {ι : Type} (T : Set (ι → ℂ)) : Prop := ∀ x ∈ T, ∀ c : ℂ, c ≠ 0 → c • x ∈ T

def evalDef_21 : Prop := ∀ A, auxDef_8161 fun f Y => complexDef_386 A f Y → ∃ G : aux_sym_8618 f, aux_sym_6157 G.H ∧ ∀ g, (∃ p ∈ G.Γ, eval p g ≠ 0) →
  ∃ n Z, aux_sym_9930 G Z ∧ (· ∘ Sum.inl) '' Z = f.aux_sym_387^[n] '' Y ∧ ∃ p ∈ Z, eval p g ≠ 0
def auxDef_10636 : Prop := ∀ H, (∀ A n, W.auxDef_2880 H (W.auxDef_168 A) n) → W.auxDef_12987 H → W.auxDef_6783 H → evalDef_21
def idealRingHomAlgHomDef_3 : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [IsDomain R] [Algebra ℂ A] [Algebra ℂ R] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ R] (j : A →ₐ[ℂ] R),
  ∃ g : R, g ≠ 0 ∧ ∀ (P : Ideal R) (q : Ideal A), P.IsPrime → q.IsPrime → g ∉ P → RingHom.ker j ≤ q → q ≤ P.comap j → ∃ P' ≤ P, P'.IsPrime ∧ P'.comap j = q
def idealComplexFrequentlyDef : Prop := (∀ (ι : Type) [Fintype ι] (T : Set (ι → ℂ)) (w : Ideal (aux_sym_360 ι)), w.IsPrime → (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ w) →
    ∃ q ≤ w, q.IsPrime ∧ (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ q) ∧ ∃ᶠ y in gen q, y ∈ T) ∧
  ∀ N (T : Set (aux_sym_3628 N)), Cone T → ∀ x ∈ aux_sym_5085 T, x ≠ 0 → ∃ S, AuxNs4790 S ∧ x ∈ S ∧ S ⊆ aux_sym_5085 T ∧ auxDef_7163 T S
def auxDef_13956 : Prop := ∀ (κ R : Type) [Fintype κ] [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R) (j : aux_sym_360 κ →ₐ[ℂ] R) (θ : κ → aux_sym_360 κ),
  φ.toRingHom.IsIntegral → (bind₁ θ : aux_sym_360 κ →ₐ[ℂ] aux_sym_360 κ).toRingHom.IsIntegral → (∀ x, φ (j x) = j (bind₁ θ x)) → ∃ g : R, g ≠ 0 ∧ ∀ (T : Set (κ → ℂ)) (w : Ideal R),
    (∀ s ∈ T, aux_sym_8204 (ev θ) s ∧ s ∈ aux_sym_1908 (RingHom.ker j)) → w.IsPrime → g ∉ w → (∀ P, (∀ y ∈ T, eval y P = 0) → j P ∈ w) → ∀ a ∉ w,
      ∃ P : Ideal R, P.IsPrime ∧ a ∉ P ∧ aux_sym_8204 (Ideal.comap φ) P ∧ ∀ Q, (∀ y ∈ T, eval y Q = 0) → j Q ∈ P
def aux_sym_7290 : Prop := ∀ M D (θ : AuxNs1847 ℂ M D), 2 ≤ D → Cone θ.aux_decl_996 ∧ (∀ x ∈ θ.aux_decl_996, x ∈ aux_sym_5085 {y | aux_sym_8204 θ.aux_sym_387 y ∧ ∃ c : ℂ, c ≠ 0 ∧ y = c • x}) ∧
  ∀ n, (∀ x, θ.aux_sym_387^[n] x ∈ θ.aux_decl_996 ↔ x ∈ θ.aux_decl_996) ∧ ∃ θ' : AuxNs1847 ℂ M (D ^ n), θ'.aux_sym_387 = θ.aux_sym_387^[n] ∧ (0 < n → θ'.aux_decl_996 = θ.aux_decl_996)
def complexDef_471 : Prop := ∀ N M D (g : AuxNs1847 ℂ N D) (θ : AuxNs1847 ℂ M D) (Δ : Set (aux_sym_10649 N M)), 2 ≤ D → auxDef_1054 Δ → (∀ p ∈ Δ, Sum.elim (g.aux_sym_387 (p ∘ .inl)) (θ.aux_sym_387 (p ∘ .inr)) ∈ Δ) →
  ∀ y ∈ g.aux_decl_996, auxDef_7163 θ.aux_decl_996 {s | Sum.elim y s ∈ Δ}
def complexDerivDef_5 : Prop := auxDef_4582 fun H => Std H → (∀ p v (c : ℂ), fderiv ℂ H.Φ p v = c • H.Φ p → v = 0) ∧ ∃ 𝒟 : Set ((V.V H × V.U H) ≃ᵃ[ℂ] V.V H × V.U H), 𝒟.Countable ∧
  (∀ γ ∈ 𝒟, ∀ p, ∃ c : ℂ, H.Φ (γ p) = c • H.Φ p) ∧ ∀ p p' (c : ℂ), H.Φ p' = c • H.Φ p → ∃ γ ∈ 𝒟, p' = γ p
def auxDef_11946 : Prop := V.auxDef_9058 fun E _ _ _ => ∀ (X : Set E) k, IsClosed X → IsClosed {q | ∃ L : Submodule ℂ E, Module.finrank ℂ L = k ∧ ∀ v ∈ L, q + v ∈ X}
def auxDef_4259 : Prop := auxDef_4582 fun H => Std H → ∀ S p, H.AuxNs219 S → H.Φ p ∈ S → ∃ p₀ L, AuxNs104 H S p₀ L ∧ p - p₀ ∈ L
def auxDef_10882 : Prop := auxDef_4582 fun H => ∀ (z z' : V.V H) L L', aux_sym_9152 H z → aux_sym_9152 H z' → T.aux_sym_9324 H L → T.aux_sym_9324 H L' → ∀ x, x - z ∈ L → x - z' ∈ L' → x ∈ closure {y | aux_sym_9152 H y ∧ y - z ∈ L ∧ y - z' ∈ L'}
def auxDef_7270 : Prop := auxDef_4582 fun {_ _ θ _} H => ∀ S S' p₀ p₁ L L' p, AuxNs104 H S p₀ L → AuxNs104 H S' p₁ L' → p - p₀ ∈ L → p - p₁ ∈ L' → H.Φ p ∈ aux_sym_5085 (θ.aux_decl_996 ∩ S ∩ S')
def complexDef_239 : Prop := auxDef_4582 fun {_ _ θ B} H => Std H → aux_sym_6157 H → ∀ S T, H.AuxNs219 S → T ⊆ B → Cone T → (∀ x ∈ aux_sym_5085 T, x ≠ 0 → x ∈ T) → auxDef_7163 θ.aux_decl_996 T →
  ∀ x ∈ S ∩ T, (∃ p, ∃ c : ℂ, x = c • H.Φ p) → x ∈ aux_sym_5085 {y ∈ S ∩ T | aux_sym_8204 θ.aux_sym_387 y}
def auxDef_3040 : Prop := auxDef_5044 fun {_ M _} h g β => ∀ G : aux_sym_8618 h, (∃ p ∈ G.Γ, p ∘ .inl ∘ β ≠ 0) → let Δ := aux_sym_1882 ℂ M G.M ∩ aux_sym_5085 ((· ∘ Sum.map β id) '' G.Γ)
  auxDef_1054 Δ ∧ (· ∘ Sum.inr) '' Δ ⊆ G.B ∧ ∀ p ∈ Δ, Sum.elim (g.aux_sym_387^[G.j] (p ∘ .inl)) (G.θ.aux_sym_387 (p ∘ .inr)) ∈ Δ
def complexEvalDef_3 : Prop := auxDef_5044 fun h g β => ∀ G : aux_sym_8618 h, aux_sym_6157 G.H → (∃ p ∈ G.Γ, p ∘ .inl ∘ β ≠ 0) → ∃ a, (∃ p ∈ G.Γ, eval p a ≠ 0) ∧ ∀ Z, aux_sym_9930 G Z → ∃ e, (∃ p ∈ Z, eval p e ≠ 0) ∧
  ∀ p ∈ Z, eval p (a * e) ≠ 0 → p ∘ .inl ∘ β ∈ g.aux_decl_996 → p ∘ .inl ∈ aux_sym_5085 {x ∈ (· ∘ Sum.inl) '' Z ∩ h.aux_decl_996 | ∃ c : ℂ, x ∘ β = c • p ∘ .inl ∘ β}
def auxDef_8147 : Prop := auxDef_5044 fun {K _ _} h g β => ∀ L (Z : Set (aux_sym_10649 K L)) a, auxDef_1054 Z → (∃ p ∈ Z, eval p a ≠ 0) → (∀ p ∈ Z, eval p a ≠ 0 → p ∘ .inl ∘ β ∈ g.aux_decl_996 →
  p ∘ .inl ∈ aux_sym_5085 {x ∈ (· ∘ Sum.inl) '' Z ∩ h.aux_decl_996 | ∃ c : ℂ, x ∘ β = c • p ∘ .inl ∘ β}) → aux_sym_8606 h g β ((· ∘ Sum.inl) '' Z)
def auxDef_8021 : Prop := auxDef_5044 fun h g β => ∀ W n, AuxNs4790 W → aux_sym_8606 h g β (h.aux_sym_387^[n] '' W) → aux_sym_8606 h g β W

theorem int (ex : complexDef_108) (aux_sym_10448 : P.complexDef_430) (aux_sym_8806 : evalDef_21) (hs : complexEvalDef_3) (aux_sym_1254 : auxDef_8147) (pu : auxDef_8021) : AuxNs2474 := by
  intro K M d h g β hd o W w D
  by_cases z : ∀ x ∈ W, x ∘ β = 0
  · exact ⟨1, w.1.2.1.imp fun _ m => ⟨m, by simp⟩, fun x m _ _ P q => D P (fun y n => q y ⟨n.symm, (z y n.2).trans (z x m).symm⟩) x m⟩
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, t, hG⟩ := aux_sym_8806 A K d h W hd w (aux_sym_10448 A K d h W hd w D)
  have it : ∀ n x, h.aux_sym_387^[n] x ∘ β = 0 → x ∘ β = 0 := fun n => by
    induction n with
    | zero => exact fun _ => id
    | succ n ih => exact fun x e => g.aux_sym_8135 _ (congrFun ((o x).symm.trans (ih _ e)))
  obtain ⟨a, a0, ha⟩ := hs K M d h g β hd o G t (by
    obtain ⟨n, Z, m, e, -⟩ := hG 1 (G.hyp.2.2.1.1.2.1.imp fun _ m => ⟨m, by simp⟩)
    by_contra k
    refine z fun x hx => it n x ?_
    obtain ⟨p, q, r⟩ := e.ge ⟨x, hx, rfl⟩
    exact by_contra fun s => k ⟨p, m.2.1.2.1 q, fun u => s (r ▸ u)⟩)
  obtain ⟨n, Z, m, e, p, p1, p2⟩ := hG a a0
  obtain ⟨b, ⟨q, aux_sym_1323, aux_sym_1492⟩, hb⟩ := ha Z m
  refine pu K M d h g β hd o W n w (e ▸ aux_sym_1254 K M d h g β hd o _ Z _ m.2.1.1 (by_contra fun k => ?_) hb)
  exact (m.2.1.1.1.2.2 a b fun y s => by_contra fun u => k ⟨y, s, u⟩).elim (fun u => p2 (u p p1)) fun u => aux_sym_1492 (u q aux_sym_1323)

end aux_sym_10601.aux_sym_7528
