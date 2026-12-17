import Proofs.MvPolynomial.MvpolyPolyMatrix230

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639
open Matrix Complex Filter Topology Classical
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 Eqv AuxNs34 AuxNs57)
open W (aux_sym_816 aux_sym_8415 auxDef_194)
open aux_sym_10278 (AuxNs363 aux_sym_9701)
open E (AuxStruct297 AuxNs181 aux_sym_3254 aux_sym_7106 aux_sym_274 AuxNs5436 auxDef_2239)
open aux_sym_6671.Lie (AuxNs120 aux_sym_1028)
open aux_sym_6671.Top (auxDef_13952 AuxNs3660)
variable (S : aux_sym_10109)

section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K]
abbrev aux_sym_6650 (n : ℕ) (K : Type) [Field K] := Submodule K (aux_sym_3583 n K)
def wt (h : aux_sym_3583 n K) (i : ℤ) : aux_sym_6650 n K := Module.End.eigenspace (ad L K h).mulVecLin i
def aux_decl_371 (h : aux_sym_3583 n K) : aux_sym_6650 n K := ⨆ i, wt L h i
def aux_sym_9307 (V : aux_sym_6650 n K) : aux_sym_6650 n K := ⨅ b ∈ V, V.comap (ad L K b).mulVecLin
def AuxNs3201 (I : aux_sym_6650 n K) : Prop := Minimal (fun V => V ≠ ⊥ ∧ aux_sym_9307 L V = ⊤) I
def aux_sym_2728 (I : aux_sym_6650 n K) (a : aux_sym_3583 n K) : Set (aux_sym_3583 n K) := {s ∈ I | ad L K s ∈ Algebra.adjoin K {ad L K a}}
structure AuxNs85 (I h_step_11544 : aux_sym_6650 n K) (a h : aux_sym_3583 n K) (h_step_36266 : aux_sym_6650 n K) : Prop where
  aux_sym_8744 : h ∈ I ∧ aux_decl_371 L h = ⊤ ∧ h_step_36266 ≤ I ⊓ wt L h 0 ∧ h_step_36266 ≠ I ∧ Lie.Sub L h_step_36266
  le : h_step_11544 ≤ h_step_36266 ⊔ ⨆ i > 0, wt L h i ∧ h_step_36266 ≤ h_step_11544 ⊔ Submodule.span K (aux_sym_2728 L I a) ⊔ ⨆ i > 0, wt L h i
  red : ∀ b ∈ h_step_36266, (∀ b' ∈ h_step_36266, b ⬝ᵥ aux_sym_9261 L K *ᵥ b' = 0) → b = 0
  tor : (minpoly K (ad L K a)).Separable ∧ (∀ b, b ∈ aux_sym_2728 L I a ↔ b ∈ h_step_36266 ∧ aux_sym_1028 L K a b = 0) ∧
    aux_sym_2728 L I a ⊆ Submodule.span K {s ∈ aux_sym_2728 L I a | aux_decl_371 L s = ⊤}
def Pair (I : aux_sym_6650 n K) (a : aux_sym_3583 n K) (h_step_36266 : aux_sym_6650 n K) : Prop := ∃ x ∈ aux_sym_2728 L I a, ¬ I ≤ aux_decl_371 L x ∧ ∃ 𝔰 ≤ I ⊓ aux_decl_371 L x, h_step_36266 ≤ aux_sym_9307 L 𝔰 ∧
  ∃ Z ∈ 𝔰, Z ≠ 0 ∧ IsNilpotent (ad L K Z)
end
def auxDef_959 (P : ∀ {n : ℕ} (_ : MatrixSumStruct n) (K : Type) [Field K], aux_sym_6650 n K → Prop) : Prop := ∀ n (L : MatrixSumStruct n) (K : Type) [Field K]
  [CharZero K] [IsAlgClosed K] I, (aux_sym_8060 L).Nonempty → AuxNs3201 L I → P L K I
def auxDef_7431 : Prop := auxDef_959 fun L K _ I => ∀ h_step_11544 < I, ∀ a ∈ h_step_11544, Lie.Sub L h_step_11544 → h_step_11544 ≠ ⊥ → (minpoly K (ad L K a)).Separable →
  (∀ b ∈ h_step_11544, (spectrum K (ad L K b)).ncard ≤ (spectrum K (ad L K a)).ncard) → ∃ h h_step_36266, AuxNs85 L I h_step_11544 a h h_step_36266
def linearMapDef_126 : Prop := auxDef_959 fun {n} L K _ I => ∀ h_step_11544 a h h_step_36266, AuxNs85 L I h_step_11544 a h h_step_36266 → ∀ b ∈ h_step_11544, ∃ x ∈ aux_sym_2728 L I a, ∀ (m : ℕ)
  (ρ : aux_sym_3583 n K →ₗ[K] aux_sym_5046 m K), (∀ u v, ρ (aux_sym_1028 L K u v) = ρ u * ρ v - ρ v * ρ u) → (ρ b).charpoly = (ρ x).charpoly
def ringHomComplexListDef (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) {K : Type} [Field K] (ε : aux_sym_5046 D.n K) (h_step_11544 : aux_sym_6650 D.n K) : Prop := ∀ σ : ℂ ≃+* K,
  ∃ (s : ℕ) (Z : Fin s → aux_sym_3583 D.n ℂ), (∀ i, ad D.L ℂ (Z i) ^ 3 = 0) ∧
    ε *ᵥ (σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • aux_sym_135 y))) ∈ h_step_11544
def AuxNs369 (D : AuxStruct54) {K : Type} [Field K] (ε : aux_sym_5046 D.n K) : Prop := ε * ε = ε ∧ (∀ a, ε * ad D.L K a = ad D.L K a * ε) ∧
  AuxNs3201 D.L (LinearMap.range ε.mulVecLin)
abbrev auxDef_8242 (l : ℕ) [Fact l.Prime] := PadicAlgCl l
def linearMapPrimeDef_2 : Prop := ∀ (D : AuxStruct54) (l : ℕ) [Fact l.Prime] (ε : aux_sym_5046 D.n (auxDef_8242 l)) h_step_11544 a h h_step_36266, ∀ y ∈ D.X, auxDef_194 D →
  (¬ ∃ g m, Nonempty (aux_sym_2281.aux_sym_280 D.L D.y₀ g m)) → AuxNs369 D ε → AuxNs85 D.L (LinearMap.range ε.mulVecLin) h_step_11544 a h h_step_36266 → ringHomComplexListDef D y ε h_step_11544 →
  Pair D.L (LinearMap.range ε.mulVecLin) a h_step_36266

section
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
def aux_sym_9275 (x : aux_sym_3583 n ℚ) : aux_sym_3583 n ℚ_[l] := fun i => x i
def aux_sym_7848 {m : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℚ_[l] := α.map Rat.cast
def aux_sym_130 (ε : aux_sym_5046 n (auxDef_8242 l)) (V : Set (aux_sym_3583 n ℚ_[l])) : aux_sym_6650 n (auxDef_8242 l) :=
  Submodule.span (auxDef_8242 l) {b | ∃ a ∈ V, b = ε *ᵥ (algebraMap ℚ_[l] (auxDef_8242 l) ∘ a)}
def aux_sym_5717 (L : MatrixSumStruct n) (g : aux_sym_5046 n ℚ_[l]) : Prop := AuxNs120 L g ∧ aux_sym_8252 1 g ∧ aux_sym_8252 1 g⁻¹
def AuxNs51 (𝔥 : aux_sym_6650 n ℚ_[l]) (m : ℕ) (g : aux_sym_5046 n ℚ_[l]) : Prop := ∀ a ∈ 𝔥, ‖a‖ ≤ 1 → ∃ b ∈ 𝔥, ‖g *ᵥ a - b‖ ≤ (l : ℝ) ^ (-m : ℤ)
variable (D : AuxStruct54) (M : ℕ) (ε : aux_sym_5046 D.n ℚ_[l])
def auxDef_9089 : Set (aux_sym_5046 D.n ℚ) := {α ∈ aux_sym_3254 D l M | aux_sym_8252 1 (ε + (1 - ε) * aux_sym_274 α) ∧ aux_sym_8252 1 (ε + (1 - ε) * aux_sym_274 α⁻¹)}
def AuxNs1071 (A : Set (aux_sym_5046 n ℚ)) : Prop := ∃ j, ∀ α ∈ A, aux_sym_10647 (l ^ j) α
def AuxStruct27 (y : aux_sym_3583 D.n ℝ) : Prop := y ∈ D.X ∧ AuxNs1071 (l := l) {α ∈ auxDef_9089 D M ε | aux_sym_816 α y = y} ∧
  ∀ U, D.AuxNs458 U y → U ≠ ⊥ → U ≠ ⊤ → AuxNs1071 (l := l) {α ∈ auxDef_9089 D M ε | U.map α.mulVecLin = U}
def aux_sym_9993 (g : aux_sym_5046 D.n ℚ_[l]) : Prop := ∀ ω ∈ W.auxDef_2239 D, g * aux_sym_274 ω = aux_sym_274 ω * g
def aux_sym_360 : Prop := AuxNs369 D ε ∧ aux_sym_8252 1 ε
def auxDef_10044 : Prop := ∃ c : ℝ, ∀ 𝒞 : Subgroup (GL (Fin D.n) ℚ_[l]), (∃ R, ∀ g ∈ 𝒞, aux_sym_8252 R g.1) →
  (∀ g ∈ 𝒞, AuxNs120 D.L g.1 ∧ aux_sym_9993 D g.1 ∧ aux_sym_8252 1 ((1 - ε) * g.1)) → ∃ β ∈ auxDef_9089 D M ε, ∀ g ∈ 𝒞, aux_sym_8252 c (aux_sym_274 β * g.1 * aux_sym_274 β⁻¹)
def AuxNs4126 : Prop := ∃ h, ε *ᵥ h = h ∧ aux_decl_371 D.L h = ⊤ ∧ ∀ b, ε *ᵥ b = b → aux_sym_1028 D.L ℚ_[l] h b = 0 → b ∈ Submodule.span ℚ_[l]
  {v | ∃ ω ∈ W.auxDef_2239 D, ∃ s, aux_decl_371 D.L s = ⊤ ∧ aux_sym_1028 D.L ℚ_[l] h s = 0 ∧ (∀ b', aux_sym_1028 D.L ℚ_[l] h b' = 0 → aux_sym_1028 D.L ℚ_[l] s b' = 0) ∧ v = aux_sym_274 ω *ᵥ s}
end
def aux_sym_8288 (D : AuxStruct54) (M : ℕ) (W : Set (aux_sym_3583 D.n ℝ)) : Prop := aux_sym_9078.F.auxDef_14139 D.X {f | ∃ k, D.AuxStruct153 M k f} W
def auxDef_1665 (P : ∀ (D : AuxStruct54) (l : ℕ) [Fact l.Prime], ℕ → aux_sym_5046 D.n ℚ_[l] → Prop) : Prop := ∀ (D : AuxStruct54) (l : ℕ) [Fact l.Prime] M ε,
  auxDef_194 D → 3 ≤ M → M.Coprime l → 3 ∣ M * l → aux_sym_360 D ε → P D l M ε
def auxDef_13449 : Prop := ∀ n (L : MatrixSumStruct n) (l : ℕ) [Fact l.Prime] (g : aux_sym_5046 n ℚ_[l]), (aux_sym_8060 L).Nonempty → aux_sym_5717 L g → (∃ a, aux_sym_5128 L g a) ∧
  ∀ a, aux_sym_5128 L g a → ad L ℚ_[l] a ∈ Algebra.adjoin ℚ_[l] {g} ∧ (∀ a', aux_sym_5128 L g a' → ∃ q : ℚ, 0 < q ∧ a' = (q : ℚ_[l]) • a) ∧
    (aux_sym_7106 (l : ℝ)⁻¹ g 1 → g ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a})
def AuxNs539 : Prop := ∀ n (L : MatrixSumStruct n) (l : ℕ) [Fact l.Prime] (𝔥 : aux_sym_6650 n ℚ_[l]) (T : aux_sym_5046 n ℚ_[l]), (aux_sym_8060 L).Nonempty → AuxNs120 L T →
  IsOfFinOrder T → 𝔥.map T.mulVecLin = 𝔥 → (∃ a, T *ᵥ a - a ∉ aux_sym_9307 L 𝔥) → ∀ r > 0, ∃ d c : ℕ, ∀ m,
    (∃ s : Finset (aux_sym_5046 n ℚ_[l]), l ^ (m * (d + 1)) ≤ c * s.card ∧ ∀ g ∈ s, aux_sym_5717 L g ∧ aux_sym_7106 r g 1 ∧ ∀ g' ∈ s, AuxNs51 𝔥 m (g⁻¹ * g') → g = g') ∧
    ∃ s : Finset (aux_sym_5046 n ℚ_[l]), s.card ≤ c * l ^ (m * d) ∧ ∀ g, aux_sym_5717 L g → g * T = T * g → ∃ g' ∈ s, aux_sym_5717 L g' ∧ AuxNs51 𝔥 m (g'⁻¹ * g)
def subringNormDef_3 : Prop := aux_sym_5566.AuxNs366 fun H _ _ => ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K], ∃ c : ℝ, ∀ g, AuxNs120 H.L g →
  ∃ a b, ∃ t ∈ aux_sym_5566.T H (⊤ : Subring K), AuxNs120 H.L a ∧ AuxNs120 H.L b ∧ g = a * t * b ∧ aux_sym_8252 c a ∧ aux_sym_8252 c b
def auxDef_756 : Prop := auxDef_1665 fun D _ _ M ε => auxDef_13952 D ∨ (∃ D₀ ι X, auxDef_13952 D₀ ∧ aux_sym_8415 D₀ D ι 1 X) → AuxNs4126 D ε → auxDef_10044 D M ε
def auxDef_9569 : Prop := ∀ (D : AuxStruct54) M 𝒲 τ, auxDef_194 D → 0 < M → 3 ∣ M → aux_sym_2902.aux_sym_995 D M 𝒲 → 𝒲.Nonempty → D.AuxNs199 D τ → (∃ x ∈ D.X, aux_sym_816 τ x = x) →
  ¬ IsOfFinOrder τ → aux_sym_816 τ '' 𝒲 ⊆ 𝒲 → 𝒲 = D.X
def auxDef_11807 : Prop := auxDef_1665 fun D l _ M ε => ∀ j 𝒲, aux_sym_2902.aux_sym_995 D (M * l ^ (j + 1)) 𝒲 → 𝒲.Nonempty → 𝒲 ≠ D.X →
  AuxNs1071 (l := l) {α ∈ auxDef_9089 D M ε | aux_sym_816 α '' 𝒲 ⊆ 𝒲}
def auxDef_691 : Prop := auxDef_1665 fun D l _ M ε => ∀ y j W, AuxStruct27 D M ε y → aux_sym_8288 D (M * l ^ (j + 1)) W → y ∈ W → W ≠ D.X →
  AuxNs1071 (l := l) {α ∈ auxDef_9089 D M ε | ∃ j' W', aux_sym_8288 D (M * l ^ (j + 1 + j')) W' ∧ aux_sym_1032 (D.aux_sym_5807 (M * l ^ (j + 1))) W' = W ∧ aux_sym_816 α '' W' ⊆ W}
def auxDef_13616 : Prop := auxDef_1665 fun D l _ M ε => auxDef_10044 D M ε → ∃ c : ℕ, ∀ y j j' W W' (A : Finset (aux_sym_5046 D.n ℚ)), AuxStruct27 D M ε y →
  aux_sym_8288 D (M * l ^ (j + 1)) W → aux_sym_8288 D (M * l ^ (j + 1 + j')) W' → aux_sym_1032 (D.aux_sym_5807 (M * l ^ (j + 1))) W' = W → y ∈ W → W ≠ D.X →
  (∀ α ∈ A, α ∈ auxDef_9089 D M ε ∧ aux_sym_816 α '' W' ⊆ W ∧ ∀ β ∈ A, aux_sym_10647 1 (α * β⁻¹) → α = β) → ∃ k₀ > 0, ∃ C, ∀ k C',
    ∃ m, A.card * k ^ aux_sym_9078.F.dim D.X {f | ∃ k, D.AuxStruct153 (M * l ^ (j + 1)) k f} W ≤ c * m ∧
      (k₀ ∣ k + C' → C ≤ C' → aux_sym_1561 (aux_sym_98 D (D.aux_sym_5807 (M * l ^ (j + 1))) (k + C')) W m)
def complexDef_444 : Prop := auxDef_1665 fun D l _ M ε => ∀ (Z : aux_sym_3583 D.n ℚ_[l]) w₀ r (z : _ → Fin r → ℂ) Δ, W.AuxNs79 D 3 w₀ z Δ → auxDef_10044 D M ε → ε *ᵥ Z = Z →
  Z ≠ 0 → IsNilpotent (ad D.L ℚ_[l] Z) → ∃ c : ℕ, ∀ y w f (B : ℕ), AuxStruct27 D M ε y → D.AuxStruct153 3 w f → (∃ b ∈ D.X, f b ≠ 0) →
    (∀ (s : ℚ_[l]), ∀ α ∈ aux_sym_3254 D l M, ‖s‖ ≤ l ^ B → aux_sym_7106 1 (aux_sym_274 α * IsNilpotent.exp (s • ad D.L ℚ_[l] Z)) 1 → f (aux_sym_816 α y) = 0) →
    l ^ B ≤ (w + 2) ^ c

structure AuxNs2746 {D₀ : AuxStruct54} (U₀ : aux_sym_5898 D₀.n) (y : aux_sym_3583 D₀.n ℝ) (k : AuxStruct297) {l : ℕ} [Fact l.Prime] {p : ℕ} (v : AuxNs5604 p) (E : ℕ) (x : aux_sym_3583 D₀.n ℝ)
    (w : ℕ → aux_sym_5527 D₀.n) (𝔱 : aux_sym_5898 D₀.n) (W : aux_sym_5046 D₀.n ℚ_[l]) : Prop where
  aux_sym_10990 : AuxNs3660 D₀ U₀ ∧ AuxNs363 D₀ ∧ D₀.aux_decl_364 y = U₀ ∧ Minimal (fun V => D₀.AuxNs458 V y ∧ V ≠ ⊥) U₀ ∧ p.Coprime (15 * l)
  pt : (S.C D₀).AuxStruct101 k y ∧ (S.C D₀).AuxStruct101 k x ∧ D₀.aux_sym_7570 𝔱 x ∧ D₀.aux_sym_5619 𝔱 = 𝔱
  aux_sym_3262 : ∀ j, w j ∈ D₀.aux_sym_5807 3 ∧ aux_sym_2711 (l ^ j) (w j).1 (w (j + 1)).1 ∧ AuxNs57 (S.C D₀) v E ((15 * l ^ j) ^ 3) (aux_sym_47 (w (3 * j)) x) y
  lim : Tendsto (fun j => aux_sym_274 (aux_sym_3395 (w j).1)) atTop (𝓝 W)
def auxDef_8819 : Prop := ∀ (D₀ : AuxStruct54) U₀ y k (l : ℕ) [Fact l.Prime] (ε : aux_sym_5046 D₀.n (auxDef_8242 l)), AuxNs3660 D₀ U₀ → AuxNs363 D₀ → D₀.aux_decl_364 y = U₀ →
  Minimal (fun V => D₀.AuxNs458 V y ∧ V ≠ ⊥) U₀ → (S.C D₀).AuxStruct101 k y → AuxNs369 D₀ ε → let h_step_11407 := aux_sym_130 ε (aux_decl_27 l (S.C D₀) k y)
  ∃ k' p, ∃ v : AuxNs5604 p, ∃ E x w, ∃ (𝔱 : aux_sym_5898 D₀.n) (W : aux_sym_5046 D₀.n ℚ_[l]) (h_step_11544 : _), ∃ a ∈ h_step_11407 ⊓ aux_sym_130 ε (W.mulVec '' (aux_sym_9275 '' (𝔱 : Set _))), AuxNs2746 S U₀ y k' v E x w 𝔱 W ∧
    aux_decl_27 l (S.C D₀) k' y = aux_decl_27 l (S.C D₀) k y ∧ h_step_11407 ≠ ⊥ ∧ h_step_11407 ≤ h_step_11544 ∧ h_step_11544 ≤ LinearMap.range ε.mulVecLin ⊓ aux_sym_9307 D₀.L h_step_11407 ∧
    Lie.Sub D₀.L h_step_11544 ∧ ringHomComplexListDef D₀ y ε h_step_11544 ∧ ∀ b ∈ h_step_11544, (spectrum (auxDef_8242 l) (ad D₀.L _ b)).ncard ≤ (spectrum (auxDef_8242 l) (ad D₀.L _ a)).ncard
structure aux_sym_5162 {D₀ D : AuxStruct54} (ι : aux_sym_3340 D₀ D) {l : ℕ} [Fact l.Prime] (𝔩 : aux_sym_6650 D₀.n ℚ_[l]) (𝔱 : aux_sym_5898 D₀.n) (W : aux_sym_5046 D₀.n ℚ_[l])
    (ε : aux_sym_5046 D.n ℚ_[l]) (t : aux_sym_5046 D.n ℚ) (W' : aux_sym_5046 D.n ℚ_[l]) (𝔥 𝔰 : aux_sym_6650 D.n ℚ_[l]) (h Z : aux_sym_3583 D.n ℚ_[l]) : Prop where
  aux_sym_10091 : auxDef_194 D ∧ (∃ X, aux_sym_8415 D₀ D ι 1 X) ∧ aux_sym_360 D ε ∧ ∀ a, aux_sym_7755 a ∈ Submodule.span ℤ {v | ∃ z x, auxDef_2239 D ⊤ z ∧ v = aux_sym_3395 z *ᵥ ι *ᵥ aux_sym_7755 x}
  tor : D.Hom D t ∧ IsOfFinOrder t ∧ aux_sym_9993 (l := l) D (aux_sym_274 t) ∧ (∀ a ∈ 𝔱, t *ᵥ ι *ᵥ a = ι *ᵥ a) ∧ aux_sym_5717 D.L W' ∧ aux_sym_9993 D W' ∧ W' * aux_sym_7848 ι = aux_sym_7848 ι * W
  aux_sym_5928 : (∃ ε', aux_sym_360 D ε' ∧ ε * ε' = 0 ∧ 𝔥 = Submodule.span ℚ_[l] {b | ∃ ω ∈ aux_sym_6671.W.auxDef_2239 D, ∃ a ∈ 𝔩, b = ε' *ᵥ aux_sym_274 ω *ᵥ aux_sym_7848 ι *ᵥ a}) ∧
    𝔥.map (W' * aux_sym_274 t * W'⁻¹).mulVecLin = 𝔥 ∧ ∃ a, (W' * aux_sym_274 t * W'⁻¹) *ᵥ a - a ∉ aux_sym_9307 D.L 𝔥
  aux_sym_3069 : aux_decl_371 D.L h = ⊤ ∧ (∀ a ∈ insert h (𝔰 : Set _), ε *ᵥ a = a ∧ (W' * aux_sym_274 t * W'⁻¹) *ᵥ a = a) ∧ Z ∈ 𝔰 ∧ Z ≠ 0 ∧
    IsNilpotent (ad D.L ℚ_[l] Z) ∧ ∀ a ∈ 𝔩, ε *ᵥ aux_sym_7848 ι *ᵥ a ∈ wt D.L h 0 ⊓ aux_sym_9307 D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i
def submoduleSubalgebraSumDef : Prop := ∀ (D : AuxStruct54) U₀ U y, auxDef_194 D → Top.AuxNs781 D U₀ → Minimal (fun V => D.AuxNs458 V y ∧ V ≠ ⊥) U₀ → D.aux_decl_364 y = U₀ →
  D.AuxNs458 U y → U ≠ ⊥ → ∃ F₄ : Subalgebra ℚ (aux_sym_5046 D.n ℚ), ↑F₄ ⊆ W.auxDef_2239 D ∧
    U = Submodule.span ℚ {b | ∃ ω ∈ F₄, ∃ a ∈ U₀, b = ω *ᵥ a} ∧ ∃ (m : ℕ) (e : Fin m → aux_sym_3583 D.n ℚ), (∀ i, e i ∈ U₀) ∧
      (∀ a ∈ U, ∃ ω : Fin m → _, (∀ i, ω i ∈ F₄) ∧ a = ∑ i, ω i *ᵥ e i) ∧
        ∀ ω : Fin m → _, (∀ i, ω i ∈ W.auxDef_2239 D) → ∑ i, ω i *ᵥ e i = 0 → ω = 0
def auxDef_2564 (P : ∀ {D₀ : AuxStruct54}, aux_sym_3583 D₀.n ℝ → AuxStruct297 → ∀ (l : ℕ) [Fact l.Prime], ℕ → aux_sym_3583 D₀.n ℝ → (ℕ → aux_sym_5527 D₀.n) → aux_sym_5898 D₀.n → aux_sym_5046 D₀.n ℚ_[l] → Prop) :
    Prop := ∀ (D₀ : AuxStruct54) U₀ y k (l : ℕ) [Fact l.Prime] p (v : AuxNs5604 p) E x w 𝔱 W, AuxNs2746 S (D₀ := D₀) U₀ y k v E x w 𝔱 W → P y k l p x w 𝔱 W
def aux_sym_672 : Prop := auxDef_2564 S fun {D₀} y k l _ _ _ _ 𝔱 W => ∀ (ε₀ : aux_sym_5046 D₀.n (auxDef_8242 l)) h_step_11544 a h₀ h_step_36266, AuxNs369 D₀ ε₀ → let h_step_11407 := aux_sym_130 ε₀ (aux_decl_27 l (S.C D₀) k y)
  let I := LinearMap.range ε₀.mulVecLin
  a ∈ h_step_11407 ⊓ aux_sym_130 ε₀ (W.mulVec '' (aux_sym_9275 '' (𝔱 : Set _))) → h_step_11407 ≠ ⊥ → h_step_11407 ≠ I → h_step_11407 ≤ h_step_11544 → h_step_11407 ≤ aux_sym_9307 D₀.L h_step_11407 → AuxNs85 D₀.L I h_step_11544 a h₀ h_step_36266 → Pair D₀.L I a h_step_36266 →
  ∃ D ι ε t W' 𝔥 𝔰 h Z, aux_sym_5162 (D := D) ι (aux_decl_27 l (S.C D₀) k y) 𝔱 W ε t W' 𝔥 𝔰 h Z ∧ AuxNs4126 D ε ∧
    ∀ M, 3 ≤ M → M.Coprime l → ∀ α ∈ auxDef_9089 D M ε, AuxStruct27 D M ε (aux_sym_816 (α * ι) y)
section
variable {D₀ D : AuxStruct54} (ι : aux_sym_3340 D₀ D) (k : AuxStruct297) (y x : aux_sym_3583 D₀.n ℝ) (Γ : Subgroup (aux_sym_5527 D.n)) (N M : ℕ) (A : Finset (aux_sym_3340 D₀ D))
def AuxNs5404 : Prop := ∀ u, AuxNs181 (S.C D) k (aux_sym_816 ι y) u → ∀ γ ∈ Γ, ∃ γ' ∈ Γ, aux_sym_2711 N (u N * γ.1) (γ'.1 * u N)
def AuxStruct232 : Set (aux_sym_3583 D.n ℝ) := {b | ∃ α ∈ A, ∃ γ₀ ∈ D₀.aux_sym_5807 3, ∃ u u₀, AuxNs181 (S.C D₀) k y u ∧ AuxNs181 (S.C D₀) k x u₀ ∧
  aux_sym_2711 (M ^ 3) (u (M ^ 3) * γ₀.1) (u₀ (M ^ 3)) ∧ b = aux_sym_816 α (aux_sym_47 γ₀ x)}
end
def finrankCoprimeComplexDef : Prop := ∀ D₀ D (ι : aux_sym_3340 D₀ D), auxDef_13952 D₀ → AuxNs363 D₀ → ∃ c : ℕ, ∀ (X : ℝ) Γ N M A k x y p (v : AuxNs5604 p) (E d : ℕ),
  submoduleLogCardDef Γ M (insert ι A) D.n X → AuxNs5727 D Γ N → N ∣ M → (∀ b ∈ ({x, y} : Set _), (S.C D₀).AuxStruct101 k b ∧ (S.C D₀).AuxNs211 k b X) →
  (S.C D).AuxStruct101 k (aux_sym_816 ι y) → (Module.finrank ℚ k + E + p : ℝ) ≤ X → M.Coprime p → AuxNs57 (S.C D₀) v E (M ^ 3) x y →
  AuxNs5404 S ι k y Γ N → auxDef_150 D Γ (AuxStruct232 S k y x M A) d → d * X ^ c < Γ.relIndex (D.aux_sym_5807 3) →
  ∃ (w : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ), (w : ℝ) ≤ (N + X) ^ c ∧ D.AuxStruct153 3 w f ∧ (∃ b ∈ D.X, f b ≠ 0) ∧ ∀ α ∈ A, f (aux_sym_816 α y) = 0
def coprimeNormExpDef : Prop := auxDef_2564 S fun {D₀} y k l _ _ x w 𝔱 W => ∀ D ι ε t W' 𝔥 𝔰 h Z M₀,
  aux_sym_5162 (D := D) ι (aux_decl_27 l (S.C D₀) k y) 𝔱 W ε t W' 𝔥 𝔰 h Z → M₀ ∣ 15 → 3 ≤ M₀ → M₀.Coprime l → 3 ∣ M₀ * l →
  ∃ k', k ≤ k' ∧ (S.C D).AuxStruct101 k' (aux_sym_816 ι y) ∧ ∀ (c : ℕ) (X₀ : ℝ), ∃ X ≥ X₀, ∃ Γ N j A B d, ∃ α₀ ∈ auxDef_9089 D M₀ ε,
    submoduleLogCardDef Γ (15 * l ^ j) (insert ι A) D.n X ∧ AuxNs5727 D Γ N ∧ N ∣ 15 * l ^ j ∧ AuxNs5404 S ι k' y Γ N ∧
    auxDef_150 D Γ (AuxStruct232 S k' y (aux_sym_47 (w (3 * j)) x) (15 * l ^ j) A) d ∧ d * X ^ c < Γ.relIndex (D.aux_sym_5807 3) ∧ (N + X + 2) ^ c < (l : ℝ) ^ (B : ℕ) ∧
    ∀ s : ℚ_[l], ∀ α ∈ aux_sym_3254 D l M₀, ‖s‖ ≤ l ^ B → aux_sym_7106 1 (aux_sym_274 α * IsNilpotent.exp (s • ad D.L ℚ_[l] Z)) 1 →
      ∃ γ ∈ D.aux_sym_5807 3, ∃ β ∈ A, α * α₀ * ι = aux_sym_3395 γ.1 * β
def linearMapPrimeDef_3 : Prop := ∀ (D₀ : AuxStruct54) U₀ y k (l : ℕ) [Fact l.Prime] (ε : aux_sym_5046 D₀.n (auxDef_8242 l)), AuxNs3660 D₀ U₀ → AuxNs363 D₀ → D₀.aux_decl_364 y = U₀ →
  Minimal (fun V => D₀.AuxNs458 V y ∧ V ≠ ⊥) U₀ → (S.C D₀).AuxStruct101 k y → AuxNs369 D₀ ε → let h_step_11407 := aux_sym_130 ε (aux_decl_27 l (S.C D₀) k y)
  let I := LinearMap.range ε.mulVecLin
  h_step_11407 = I ∨ ∃ h_step_11544 a h h_step_36266, h_step_11407 ≤ h_step_11544 ∧ h_step_11544 ≤ aux_sym_9307 D₀.L h_step_11407 ∧ a ∈ h_step_11407 ∧ ringHomComplexListDef D₀ y ε h_step_11544 ∧ AuxNs85 D₀.L I h_step_11544 a h h_step_36266 ∧ ¬ Pair D₀.L I a h_step_36266
def auxDef_9284 : Prop := aux_sym_10278.complexLogFinsetDef_2 S → auxDef_8819 S → auxDef_7431 → aux_sym_672 S → auxDef_756 → coprimeNormExpDef S → finrankCoprimeComplexDef S → complexDef_444 → linearMapPrimeDef_3 S
def auxDef_11735 : Prop := Ext S → finrankSubmoduleLinearMapDef_2 → auxDef_13449 → linearMapPrimeDef_2 → linearMapPrimeDef_3 S → primeDef_49 S
end aux_sym_6671.aux_sym_2639
