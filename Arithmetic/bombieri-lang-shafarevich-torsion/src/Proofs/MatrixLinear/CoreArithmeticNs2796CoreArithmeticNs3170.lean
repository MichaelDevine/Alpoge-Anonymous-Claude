import Proofs.MatrixLinear.ArtinGaloisNs842ArtinGaloisNs1088

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.CoreArithmeticNs2796
open MvPolynomial Filter Topology DynamicalSetting PolynomialRingsNs2250.A PolynomialRingsNs2250.ArtinGaloisNs842
open PolynomialRingsNs2250.V (CoreArithmeticNs1934 MatrixLinearNs2128 WittSubspaceNs24 ArtinGaloisNs2632)
section
variable {K M d : ℕ} (h : PolynomialRingsNs582 ℂ K d) (g : PolynomialRingsNs582 ℂ M d) (β : Fin (M + 1) → Fin (K + 1))
def CoreArithmeticNs3170 (W : Set (ArtinGaloisNs1088 K)) : Prop := ∃ A, (∃ x ∈ W, eval x A ≠ 0) ∧ ∀ x ∈ W, eval x A ≠ 0 → x ∘ β ∈ g.IsAbsExistsPred370 → x ∈ CoreArithmeticNs1934 {x' ∈ W ∩ h.IsAbsExistsPred370 | x' ∘ β = x ∘ β}
variable {h}
def CombinatoricsGraphNs978 (G : MatrixLinearNs2250 h) (Z : Set (CoreArithmeticNs3880 K G.M)) : Prop := G.H.Torsion2 ((· ∘ Sum.inr) '' Z) ∧ Maximal (fun Z' => IsArtinGaloisNeZeroPred Z' ∧ Z' ⊆ G.Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ (· ∘ Sum.inr) '' Z) Z
end
def IsMatrixLinearEqPred658 (P : ∀ {K M d : ℕ}, PolynomialRingsNs582 ℂ K d → PolynomialRingsNs582 ℂ M d → (Fin (M + 1) → Fin (K + 1)) → Prop) : Prop :=
  ∀ K M d (h : PolynomialRingsNs582 ℂ K d) (g : PolynomialRingsNs582 ℂ M d) β, 2 ≤ d → (∀ x, h.matrix_linear_exists_lem_20 x ∘ β = g.matrix_linear_exists_lem_20 (x ∘ β)) → P h g β
def CoreArithmeticNs1416 : Prop := IsMatrixLinearEqPred658 fun h g β => ∀ W, SchemesCurvesPointsNs W → IsMvpolyPolyEqZeroPred34 h.IsAbsExistsPred370 W → CoreArithmeticNs3170 h g β W
def Cone {ι : Type} (T : Set (ι → ℂ)) : Prop := ∀ x ∈ T, ∀ c : ℂ, c ≠ 0 → c • x ∈ T

def IsMatrixLinearExistsPred428 : Prop := ∀ A, IsMatrixLinearEqPred1128 fun f Y => IsAbsLtPred16 A f Y → ∃ G : MatrixLinearNs2250 f, CombinatoricsGraphNs618 G.H ∧ ∀ g, (∃ p ∈ G.Γ, eval p g ≠ 0) →
  ∃ n Z, CombinatoricsGraphNs978 G Z ∧ (· ∘ Sum.inl) '' Z = f.matrix_linear_exists_lem_20^[n] '' Y ∧ ∃ p ∈ Z, eval p g ≠ 0
def IsMatrixLinearEqPred1500 : Prop := ∀ H, (∀ A n, W.IsArtinGaloisEqPred454 H (W.polynomialRingsDef_30 A) n) → W.IsArtinGaloisExistsPred520 H → W.MatrixStruct62 H → IsMatrixLinearExistsPred428
def IdealPrimeStruct30 : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [IsDomain R] [Algebra ℂ A] [Algebra ℂ R] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ R] (j : A →ₐ[ℂ] R),
  ∃ g : R, g ≠ 0 ∧ ∀ (P : Ideal R) (q : Ideal A), P.IsPrime → q.IsPrime → g ∉ P → RingHom.ker j ≤ q → q ≤ P.comap j → ∃ P' ≤ P, P'.IsPrime ∧ P'.comap j = q
def IdealPrimeStruct10 : Prop := (∀ (ι : Type) [Fintype ι] (T : Set (ι → ℂ)) (w : Ideal (CoreArithmeticNs226 ι)), w.IsPrime → (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ w) →
    ∃ q ≤ w, q.IsPrime ∧ (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ q) ∧ ∃ᶠ y in gen q, y ∈ T) ∧
  ∀ N (T : Set (ArtinGaloisNs1088 N)), Cone T → ∀ x ∈ CoreArithmeticNs1934 T, x ≠ 0 → ∃ S, SchemesCurvesPointsNs S ∧ x ∈ S ∧ S ⊆ CoreArithmeticNs1934 T ∧ IsMvpolyPolyEqZeroPred34 T S
def IsCoreArithmeticExistsPred514 : Prop := ∀ (κ R : Type) [Fintype κ] [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R) (j : CoreArithmeticNs226 κ →ₐ[ℂ] R) (θ : κ → CoreArithmeticNs226 κ),
  φ.toRingHom.IsIntegral → (bind₁ θ : CoreArithmeticNs226 κ →ₐ[ℂ] CoreArithmeticNs226 κ).toRingHom.IsIntegral → (∀ x, φ (j x) = j (bind₁ θ x)) → ∃ g : R, g ≠ 0 ∧ ∀ (T : Set (κ → ℂ)) (w : Ideal R),
    (∀ s ∈ T, MatrixLinearNs2128 (ev θ) s ∧ s ∈ IsMvpolyPolyIdealLePred6 (RingHom.ker j)) → w.IsPrime → g ∉ w → (∀ P, (∀ y ∈ T, eval y P = 0) → j P ∈ w) → ∀ a ∉ w,
      ∃ P : Ideal R, P.IsPrime ∧ a ∉ P ∧ MatrixLinearNs2128 (Ideal.comap φ) P ∧ ∀ Q, (∀ y ∈ T, eval y Q = 0) → j Q ∈ P
def MatrixLinearSpanNs2 : Prop := ∀ M D (θ : PolynomialRingsNs582 ℂ M D), 2 ≤ D → Cone θ.IsAbsExistsPred370 ∧ (∀ x ∈ θ.IsAbsExistsPred370, x ∈ CoreArithmeticNs1934 {y | MatrixLinearNs2128 θ.matrix_linear_exists_lem_20 y ∧ ∃ c : ℂ, c ≠ 0 ∧ y = c • x}) ∧
  ∀ n, (∀ x, θ.matrix_linear_exists_lem_20^[n] x ∈ θ.IsAbsExistsPred370 ↔ x ∈ θ.IsAbsExistsPred370) ∧ ∃ θ' : PolynomialRingsNs582 ℂ M (D ^ n), θ'.matrix_linear_exists_lem_20 = θ.matrix_linear_exists_lem_20^[n] ∧ (0 < n → θ'.IsAbsExistsPred370 = θ.IsAbsExistsPred370)
def IsAbsLePred152 : Prop := ∀ N M D (g : PolynomialRingsNs582 ℂ N D) (θ : PolynomialRingsNs582 ℂ M D) (Δ : Set (CoreArithmeticNs3880 N M)), 2 ≤ D → IsArtinGaloisNeZeroPred Δ → (∀ p ∈ Δ, Sum.elim (g.matrix_linear_exists_lem_20 (p ∘ .inl)) (θ.matrix_linear_exists_lem_20 (p ∘ .inr)) ∈ Δ) →
  ∀ y ∈ g.IsAbsExistsPred370, IsMvpolyPolyEqZeroPred34 θ.IsAbsExistsPred370 {s | Sum.elim y s ∈ Δ}
def IsDerivExistsPred : Prop := IsMatrixLinearLePred62 fun H => Std H → (∀ p v (c : ℂ), fderiv ℂ H.Φ p v = c • H.Φ p → v = 0) ∧ ∃ 𝒟 : Set ((V.V H × V.U H) ≃ᵃ[ℂ] V.V H × V.U H), 𝒟.Countable ∧
  (∀ γ ∈ 𝒟, ∀ p, ∃ c : ℂ, H.Φ (γ p) = c • H.Φ p) ∧ ∀ p p' (c : ℂ), H.Φ p' = c • H.Φ p → ∃ γ ∈ 𝒟, p' = γ p
def ContClosedLogStruct : Prop := V.IsPolynomialRingsEqPred1054 fun E _ _ _ => ∀ (X : Set E) k, IsClosed X → IsClosed {q | ∃ L : Submodule ℂ E, Module.finrank ℂ L = k ∧ ∀ v ∈ L, q + v ∈ X}
def IsMatrixLinearExistsPred182 : Prop := IsMatrixLinearLePred62 fun H => Std H → ∀ S p, H.Torsion2 S → H.Φ p ∈ S → ∃ p₀ L, WittSubspaceNs24 H S p₀ L ∧ p - p₀ ∈ L
def IsAbsMemPred38 : Prop := IsMatrixLinearLePred62 fun H => ∀ (z z' : V.V H) L L', ArtinGaloisNs2632 H z → ArtinGaloisNs2632 H z' → T.MatrixLinearNs2466 H L → T.MatrixLinearNs2466 H L' → ∀ x, x - z ∈ L → x - z' ∈ L' → x ∈ closure {y | ArtinGaloisNs2632 H y ∧ y - z ∈ L ∧ y - z' ∈ L'}
def IsMatrixLinearMemPred50 : Prop := IsMatrixLinearLePred62 fun {_ _ θ _} H => ∀ S S' p₀ p₁ L L' p, WittSubspaceNs24 H S p₀ L → WittSubspaceNs24 H S' p₁ L' → p - p₀ ∈ L → p - p₁ ∈ L' → H.Φ p ∈ CoreArithmeticNs1934 (θ.IsAbsExistsPred370 ∩ S ∩ S')
def IsAbsExistsPred150 : Prop := IsMatrixLinearLePred62 fun {_ _ θ B} H => Std H → CombinatoricsGraphNs618 H → ∀ S T, H.Torsion2 S → T ⊆ B → Cone T → (∀ x ∈ CoreArithmeticNs1934 T, x ≠ 0 → x ∈ T) → IsMvpolyPolyEqZeroPred34 θ.IsAbsExistsPred370 T →
  ∀ x ∈ S ∩ T, (∃ p, ∃ c : ℂ, x = c • H.Φ p) → x ∈ CoreArithmeticNs1934 {y ∈ S ∩ T | MatrixLinearNs2128 θ.matrix_linear_exists_lem_20 y}
def MatrixStruct20 : Prop := IsMatrixLinearEqPred658 fun {_ M _} h g β => ∀ G : MatrixLinearNs2250 h, (∃ p ∈ G.Γ, p ∘ .inl ∘ β ≠ 0) → let Δ := absDef_100 ℂ M G.M ∩ CoreArithmeticNs1934 ((· ∘ Sum.map β id) '' G.Γ)
  IsArtinGaloisNeZeroPred Δ ∧ (· ∘ Sum.inr) '' Δ ⊆ G.B ∧ ∀ p ∈ Δ, Sum.elim (g.matrix_linear_exists_lem_20^[G.j] (p ∘ .inl)) (G.θ.matrix_linear_exists_lem_20 (p ∘ .inr)) ∈ Δ
def IsAbsExistsPred220 : Prop := IsMatrixLinearEqPred658 fun h g β => ∀ G : MatrixLinearNs2250 h, CombinatoricsGraphNs618 G.H → (∃ p ∈ G.Γ, p ∘ .inl ∘ β ≠ 0) → ∃ a, (∃ p ∈ G.Γ, eval p a ≠ 0) ∧ ∀ Z, CombinatoricsGraphNs978 G Z → ∃ e, (∃ p ∈ Z, eval p e ≠ 0) ∧
  ∀ p ∈ Z, eval p (a * e) ≠ 0 → p ∘ .inl ∘ β ∈ g.IsAbsExistsPred370 → p ∘ .inl ∈ CoreArithmeticNs1934 {x ∈ (· ∘ Sum.inl) '' Z ∩ h.IsAbsExistsPred370 | ∃ c : ℂ, x ∘ β = c • p ∘ .inl ∘ β}
def IsAbsExistsPred218 : Prop := IsMatrixLinearEqPred658 fun {K _ _} h g β => ∀ L (Z : Set (CoreArithmeticNs3880 K L)) a, IsArtinGaloisNeZeroPred Z → (∃ p ∈ Z, eval p a ≠ 0) → (∀ p ∈ Z, eval p a ≠ 0 → p ∘ .inl ∘ β ∈ g.IsAbsExistsPred370 →
  p ∘ .inl ∈ CoreArithmeticNs1934 {x ∈ (· ∘ Sum.inl) '' Z ∩ h.IsAbsExistsPred370 | ∃ c : ℂ, x ∘ β = c • p ∘ .inl ∘ β}) → CoreArithmeticNs3170 h g β ((· ∘ Sum.inl) '' Z)
def IsMatrixExistsPred140 : Prop := IsMatrixLinearEqPred658 fun h g β => ∀ W n, SchemesCurvesPointsNs W → CoreArithmeticNs3170 h g β (h.matrix_linear_exists_lem_20^[n] '' W) → CoreArithmeticNs3170 h g β W

theorem int (ex : IsLogHeightFinrankExistsPred4) (matrix_linear_le_lem_2338 : P.IsDetEventuallyPred) (scheme_eq_lem_284 : IsMatrixLinearExistsPred428) (hs : IsAbsExistsPred220) (abs_lt_lem_58 : IsAbsExistsPred218) (pu : IsMatrixExistsPred140) : CoreArithmeticNs1416 := by
  intro K M d h g β hd o W w D
  by_cases z : ∀ x ∈ W, x ∘ β = 0
  · exact ⟨1, w.1.2.1.imp fun _ m => ⟨m, by simp⟩, fun x m _ _ P q => D P (fun y n => q y ⟨n.symm, (z y n.2).trans (z x m).symm⟩) x m⟩
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, t, hG⟩ := scheme_eq_lem_284 A K d h W hd w (matrix_linear_le_lem_2338 A K d h W hd w D)
  have it : ∀ n x, h.matrix_linear_exists_lem_20^[n] x ∘ β = 0 → x ∘ β = 0 := fun n => by
    induction n with
    | zero => exact fun _ => id
    | succ n ih => exact fun x e => g.prop_fld_1726 _ (congrFun ((o x).symm.trans (ih _ e)))
  obtain ⟨a, a0, ha⟩ := hs K M d h g β hd o G t (by
    obtain ⟨n, Z, m, e, -⟩ := hG 1 (G.hyp.2.2.1.1.2.1.imp fun _ m => ⟨m, by simp⟩)
    by_contra k
    refine z fun x hx => it n x ?_
    obtain ⟨p, q, r⟩ := e.ge ⟨x, hx, rfl⟩
    exact by_contra fun s => k ⟨p, m.2.1.2.1 q, fun u => s (r ▸ u)⟩)
  obtain ⟨n, Z, m, e, p, p1, p2⟩ := hG a a0
  obtain ⟨b, ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩, hb⟩ := ha Z m
  refine pu K M d h g β hd o W n w (e ▸ abs_lt_lem_58 K M d h g β hd o _ Z _ m.2.1.1 (by_contra fun k => ?_) hb)
  exact (m.2.1.1.1.2.2 a b fun y s => by_contra fun u => k ⟨y, s, u⟩).elim (fun u => p2 (u p p1)) fun u => core_arithmetic_exists_lem_182 (u q witt_subspace_eq_lem_336)

end PolynomialRingsNs2250.CoreArithmeticNs2796
