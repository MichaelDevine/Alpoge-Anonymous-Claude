import Proofs.NumberField.NumberFieldMvpolyPoly139
import Proofs.Matrix.MatrixRingHomAlgHomDefs
import Proofs.Derivation.DerivationMvpolyMatrixDefs4

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.C
open Matrix MvPolynomial NumberField aux_sym_6671 aux_sym_6671.aux_sym_7961
open aux_sym_4702 (aux_sym_6157 AuxNs895 Is aux_sym_4014)
open AuxNs6498 (AuxNs38 DerivationMatrixDetStruct AuxNs1678 aux_decl_38)
open aux_sym_2962 (AuxStruct76)
open aux_sym_2206 (aux_sym_1752 aux_sym_6424 aux_sym_5232 aux_sym_6522 aux_sym_10607)
open M (aux_sym_10787 aux_sym_6799 aux_sym_5458 aux_sym_67 aux_sym_7035 aux_sym_2741 aux_sym_4881 AuxStruct27)

section
variable (R : ℕ) {σ B : Type} [Fintype σ] [CommRing B] (ρ : σ → B)
def aux_sym_10005 (a : B) : Prop := ∃ P, aux_sym_1601 R P ∧ a = aeval ρ P
def aux_sym_5771 : Prop := Fintype.card σ ≤ R ∧ Subring.closure (Set.range ρ) = ⊤ ∧ aux_sym_7604 R fun ξ : σ → ℂ => ∃ x : B →+* ℂ, ξ = x ∘ ρ
def mvpolyFinsetCoeffDef_7 {N n : ℕ} (P : aux_sym_6279 B N n) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) : Prop := aux_sym_5771 R ρ ∧
  (∀ b, aux_sym_10005 R ρ (P.t b) ∧ (∀ i, aux_sym_10005 R ρ (P.d b (ρ i))) ∧ ∀ i, aux_sym_10005 R ρ (P.l b i) ∧ ∀ j, aux_sym_10005 R ρ (P.Γ b i j)) ∧
  (∀ i, aux_sym_10005 R ρ (P.h i) ∧ ∀ j k, aux_sym_10005 R ρ (P.c i j k)) ∧ ∀ Q ∈ 𝒬, (P.τ Q).totalDegree ≤ R ∧ ∀ e, aux_sym_10005 R ρ ((P.τ Q).coeff e)
end
def mvpolyIdealRingHomDef_9 (N R : ℕ) {s : AuxNs38} {σ B : Type} [CommRing B] (ρ : σ → B) (P : aux_sym_6279 B s.N s.m) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop :=
  ∀ 𝔪 : Ideal B, 𝔪.IsMaximal → (N : B) ∉ 𝔪 → ∃ (U : Type) (_ : CommRing U) (_ : IsDomain U) (ι : B →+* U) (g : aux_sym_5046 s.N U) (n : ℕ)
    (υ : Fin n → U) (q : Ideal U), IsUnit (N : U) ∧ ι.Etale ∧ AuxNs199 P 𝒬 ι g ∧ q.IsPrime ∧ q.comap ι = 𝔪 ∧ aux_sym_5771 R υ ∧ (∀ i, aux_sym_10005 R υ (ι (ρ i))) ∧
      ∀ b d a, (∀ j, d (ι (P.t j)) = if b = j then 1 else 0) → aux_sym_10149 P ι g d a → (∀ i, aux_sym_10005 R υ (d (υ i))) ∧ ∀ i, aux_sym_10005 R υ (a i)
def mvpolyRingHomPrimeDef_7 (N₀ : ℕ) {s : AuxNs38} {B : Type} [CommRing B] (P : aux_sym_6279 B s.N s.m) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop :=
  ∀ p e : ℕ, p.Prime → ¬ p ∣ N₀ → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (x : B →+* k), (∀ a, x a ^ p ^ e = x a) →
    ∃ (U : Type) (_ : CommRing U) (ι : B →+* U) (g : aux_sym_5046 s.N U) (y : U →+* k), ι.Etale ∧ AuxNs199 P 𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
structure MvpolyPrimeFinsetStruct (R : ℕ) (s : AuxNs38) {l : ℕ} (H : aux_sym_7836.AuxNs4060 s.N l) (μ : Fin l → ℤ) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop
    extends AuxStruct242 s H μ 𝒬 where
  sz : aux_sym_270 s.L R ∧ l ≤ R ∧ (∀ i a, |H.wt i a| ≤ R) ∧ (∀ a, |μ a| ≤ R) ∧ ∀ Q ∈ 𝒬, aux_sym_1601 R Q
  out : ∃ S : Finset (aux_sym_5046 s.N ℚ), (∀ δ ∈ S, ∀ i j, aux_sym_1701 R (δ i j)) ∧ ∀ g, Lie.AuxNs120 H.L g → ∃ δ ∈ S, ∃ k ∈ aux_sym_5566.G H ⊤ ⊤, g = k * aux_decl_38 δ
  lang : ∀ (p e : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime → R < p → 0 < e → ∀ g : aux_sym_5046 s.N k, Lie.AuxNs120 H.L g →
    Commute g (aux_sym_5325 s k) → (∀ Q ∈ 𝒬, aux_sym_6682 (Int.castRingHom k) g Q = map (Int.castRingHom k) Q) → ∃ u : aux_sym_5046 s.N k, Lie.AuxNs120 H.L u ∧
      Commute u (aux_sym_5325 s k) ∧ (∀ Q ∈ 𝒬, aux_sym_6682 (Int.castRingHom k) u Q = map (Int.castRingHom k) Q) ∧ u.map (· ^ p ^ e) * g = u
variable (F : ℕ → ℕ)
def auxDef_4789 (Q : ∀ (_ : ℕ) {σ B : Type} [Fintype σ] [CommRing B], (σ → B) → Prop) : Prop :=
  ∀ R (σ B : Type) [Fintype σ] [CommRing B] [IsDomain B] [CharZero B] (ρ : σ → B), aux_sym_6058 R → aux_sym_5771 R ρ → Q R ρ
def ringHomComplexCardDef_2 : Prop := auxDef_4789 fun R _ B _ _ ρ => ∀ (ι : Type) [Fintype ι] (a : ι → B) b, Fintype.card ι ≤ R → (∀ i, aux_sym_10005 R ρ (a i)) → aux_sym_10005 R ρ b →
  (∀ x : B →+* ℂ, (∀ i, x (a i) = 0) → x b = 0) → ∃ N e : ℕ, 0 < N ∧ N ≤ F R ∧ e ≤ F R ∧ ∃ c : ι → B, (∀ i, aux_sym_10005 (F R) ρ (c i)) ∧
    N * b ^ e = ∑ i, c i * a i
def localizationAlgHomDef_7 : Prop := auxDef_4789 fun R _ B _ _ ρ => ∀ n (t : Fin n → B) (N : ℕ), (∀ b, aux_sym_10005 R ρ (t b)) → 0 < N →
  aux_sym_10607 (algebraMap B (Localization.Away (N : B)) ∘ t) → aux_sym_10607 (algebraMap B (Localization.Away ((F R).factorial : B)) ∘ t)
def complexDef_115 : Prop := auxDef_4789 fun R _ B _ _ ρ => ∀ (s : AuxNs38) l (H : aux_sym_7836.AuxNs4060 s.N l) μ 𝒬 (P : aux_sym_6279 B s.N s.m), MvpolyPrimeFinsetStruct R s H μ 𝒬 → P.AuxNs149 → mvpolyFinsetCoeffDef_7 R ρ P 𝒬 →
  (∀ ε : B →+* ℂ, ∃ g, AuxNs199 P 𝒬 ε g) → aux_sym_10607 (algebraMap B (Localization.Away (R.factorial : B)) ∘ P.t) →
    ∀ N, 0 < N → (F R).factorial ∣ N → mvpolyRingHomPrimeDef_7 N P 𝒬 ∧ mvpolyIdealRingHomDef_9 N (F N) ρ P 𝒬
def algHomDef_249 : Prop := ∀ R N (s : AuxNs38) (σ B B' : Type) [CommRing B] [CommRing B'] [Algebra B B'] [IsLocalization.Away (N : B) B'] (ρ : σ → B)
  (P : aux_sym_6279 B s.N s.m) P' 𝒬, P.aux_sym_10408 (algebraMap B B') 𝒬 P' → mvpolyIdealRingHomDef_9 N R ρ P 𝒬 →
    mvpolyIdealRingHomDef_9 1 R (algebraMap B B' ∘ ρ) P' 𝒬
def aux_sym_9917 (R : ℕ) {K : aux_sym_6424} (ζ : 𝓞 K) : Prop := aux_sym_1701 R ζ ∧ K = .adjoin ℚ {((ζ : K) : ℂ)}
def auxDef_1620 : Prop := ∀ R, aux_sym_6058 R → ∃ (ζ : 𝓞 (aux_sym_10787 R)) (N : ℕ), 0 < N ∧ N ≤ F R ∧ aux_sym_9917 (F R) ζ ∧
  (∀ z, aux_sym_1701 R z → aux_sym_10005 (F R) ![((ζ : aux_sym_10787 R) : ℂ), (N : ℂ)⁻¹] z) ∧ (∀ a : 𝓞 (aux_sym_10787 R), ((a : aux_sym_10787 R) : ℂ) ∈ Subring.closure {((ζ : aux_sym_10787 R) : ℂ), (N : ℂ)⁻¹}) ∧
    Ab (F R) fun p V => ∀ a ∈ aux_sym_10787 R, V.valuation a < 1 → a / p ∈ V

def aux_sym_7106 (D : AuxStruct54) (α : aux_sym_5046 D.n ℚ) (y : aux_sym_3583 D.n ℝ) : Prop := aux_sym_4062 α *ᵥ y = y ∧ ∃ (V : ValuationSubring ℂ) (e : ℂ), e ≠ 0 ∧ V.valuation e < 1 ∧
  LinearMap.range (D.pm y).mulVecLin ≤ ⨆ l, ⨆ _ : V.valuation l = V.valuation e, Module.End.eigenspace (aux_decl_38 α).mulVecLin l
section
variable {D : AuxStruct54} {K : AuxStruct76 D} {μ : aux_sym_601 K} {n : ℕ} (c : aux_sym_7961.AuxNs165 μ n)
def aux_decl_156 (w : List (Fin n)) (b : Fin n) (w' : List (Fin n)) (b' : Fin n) : μ.M := c.row w b ⬝ᵥ (aux_sym_9261 D.L μ.M)⁻¹ *ᵥ c.row w' b'
def auxDef_9257 (a : μ.M) : Prop := ∀ γ ∈ D.aux_sym_5807 3, ∀ π, μ.AuxNs1905 (aux_sym_5088 γ) π → π a = a
end
def submoduleComplexDef_34 : Prop := ∀ (D : AuxStruct54) (W : Submodule ℂ (aux_sym_3583 D.n ℂ)), (∀ x, aux_sym_2312 D x → x ∈ W) → (∀ γ ∈ D.aux_sym_5807 3, ∀ x ∈ W, aux_decl_38 (aux_sym_5088 γ) *ᵥ x ∈ W) →
  ∀ z, ∀ x ∈ W, ad D.L ℂ z *ᵥ x ∈ W
def auxDef_2013 : Prop := auxDef_13530 fun {D _} μ {n} c => ∀ N α π y (P : aux_sym_6279 μ.M N n) (e Z : aux_sym_5046 N μ.M) (w : Fin N → List (Fin n)) (b : Fin N → Fin n),
  D.AuxNs199 D α → aux_sym_7106 D α y → μ.AuxNs1905 α π → c.aux_sym_8954 y → (∀ i, P.t i = c.t i ∧ auxDef_9257 (c.t i) ∧ ∀ a, P.d i a = c.δ i a) →
  (∀ i j, (P.l i j ∈ μ.O y ∧ auxDef_9257 (P.l i j)) ∧ ∀ k, P.Γ i j k ∈ μ.O y ∧ auxDef_9257 (P.Γ i j k) ∧ e j k ∈ μ.O y ∧ Z j k ∈ μ.O y ∧ auxDef_9257 (Z j k)) →
  Z * (of fun i => P.aux_sym_3864 (w i) (b i)) = 1 → (P.l.map (μ.val y)).rank = n →
  (∀ i, e.map (P.d i) + e * P.Γ i = P.aux_sym_281 π.toRingHom (P.d i) * e) → P.l.map π * e = (of fun b i => P.d i (π (P.t b))) * P.l →
    ∀ u a, c.row u a = (P.aux_sym_3864 u a ᵥ* Z) ᵥ* of fun i => c.row (w i) (b i)
def listDef_85 : Prop := auxDef_1665 fun {_ D} o _ {_} μ ψ {n} a c x L => ∀ s E₀, aux_sym_5171 D s E₀ → ∃ (P : aux_sym_6279 L s.N n) (w : Fin s.N → List (Fin n)) (b : Fin s.N → Fin n),
  P.AuxNs149 ∧ a.AuxNs346 P ∧ Real c P (ψ.comp L.subtype) (of fun i => c.row (w i) (b i)) ∧ ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr x))).rank = s.N ∧
    ∀ i, (w i).length ≤ 2 ∧ P.aux_sym_3864 (w i) (b i) = Pi.single i 1 ∧ (P.h i = 0 ∨ P.h i = -1)
def auxDef_12215 : Prop := auxDef_13530 fun {D _} μ {n} c => ∀ N (A : Type) [CommRing A] (P : aux_sym_6279 A N n) (φ : A →+* μ.M) 𝓔, Real c P φ 𝓔 →
  𝓔 * (aux_sym_9261 D.L μ.M)⁻¹ * 𝓔ᵀ * (of fun i j => φ (P.c i * P.c j).trace) = 1 ∧
    ∀ b j k, φ ((P.l b ᵥ* P.c j) k) = φ (∑ i, (P.l i k * P.aux_sym_3864 [i] b j - P.l i j * P.aux_sym_3864 [i] b k))
def complexDef_246 : Prop := auxDef_11751 fun {T D} o m => ∀ (K : AuxStruct76 D) (h : K.N = T.n), ∃ t : ℂ, t ≠ 0 ∧ ∀ I, ∀ y ∈ D.X, T.ev (o.sec y) (m.J I) =
  t * aux_sym_2902.aux_decl_357 K.toAuxStruct68 (fun i x => T.ev (o.sec x) (m.z (I (i.cast (congrArg (· + 1) h))))) y ^ T.k
abbrev aux_sym_7815 (n : ℕ) := (Fin 3 → Option (Fin n)) × Fin n
def aux_sym_197 {n : ℕ} (u : aux_sym_7815 n) : List (Fin n) := (List.ofFn u.1).reduceOption
section
variable (R : ℕ) {T : aux_sym_6157} {D : AuxStruct54} (o : AuxNs895 T D) (m : T.aux_sym_6412)
def aux_sym_10453 : Prop := D.n ≤ R ∧ aux_sym_7035 m R ∧ ∃ x g, aux_sym_7106 D (o.mat g) (o.pr x) ∧ aux_sym_2741 m R x ∧ aux_sym_4881 m R m g
def aux_sym_11009 (ξ : T.X) (ε : T.F →+* ℂ) : Prop := AuxStruct27 ξ ∧ ∀ f, Val ⊥ ξ f (ε f)
def aux_sym_9773 {n : ℕ} (a : AuxStruct245 m n) (S : T.R → Prop) (f : T.F) : Prop := ∃ e ≤ R, ∃ Φ ∈ T.aux_sym_35 m.Γ, S Φ ∧
  T.aux_sym_235 (e * (T.k * (T.n + 1) + 2)) Φ ∧ T.φ f * T.ι (m.z (a.I 0) * m.J a.I) ^ e = T.ι Φ
end
def auxDef_10322 (Q : ∀ {T : aux_sym_6157} (_ : T.aux_sym_6412) (_ : ℕ), T.X → (T.F →+* ℂ) → Prop) : Prop := M.auxDef_2177 fun _ m R => ∀ ξ ε, aux_sym_11009 ξ ε → Q m R ξ ε
def auxDef_2796 : Prop := auxDef_10322 fun {_} m R ξ ε => ∀ n (a : AuxStruct245 m n) i f, a.AuxStruct101 ξ → aux_sym_9152 ℂ R (aux_sym_6799 m ξ) (ε f) → aux_sym_9152 ℂ (F R) (aux_sym_6799 m ξ) (ε (a.d i f))
def complexCardDef_7 : Prop := auxDef_10322 fun {T} m R ξ ε => ∀ (ι : Type) [Fintype ι] (f : ι → T.F), Fintype.card ι ≤ R → aux_sym_9152 ℂ R (aux_sym_6799 m ξ) (ε ∘ f) →
  ∃ S : (ι → ℂ) → Prop, aux_sym_7604 (F R) S ∧ S (ε ∘ f) ∧ ∀ v, S v → ∃ x, ∀ i, Val ⊥ x (f i) (v i)
def complexDef_564 : Prop := auxDef_10322 fun {T} m R ξ ε => ∀ D (o : AuxNs895 T D) (K : AuxStruct76 D) (μ : aux_sym_601 K) ψ n (a a' : AuxStruct245 m n) (c c' : aux_sym_7961.AuxNs165 μ n) g π, aux_decl_878 μ o m ψ →
  (∀ b, ψ (a.t b) = c.t b ∧ ψ (a'.t b) = c'.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f) ∧ ψ (a'.d b f) = c'.δ b (ψ f)) → μ.AuxNs1905 (o.mat g) π →
  aux_sym_4881 m R m g → a.AuxStruct101 ξ → a'.AuxStruct101 ξ → ∃ κ : aux_sym_7815 n → aux_sym_7815 n → T.F, aux_sym_9152 ℂ (F R) (aux_sym_6799 m ξ) (fun u v => ε (κ u v)) ∧
    (∀ x, a.AuxStruct101 x → a'.AuxStruct101 (g • x) → ∀ u v, ∃ z, Val ⊥ x (κ u v) z) ∧ ∀ u, (π ∘ c'.row (aux_sym_197 u) u.2) ᵥ* (aux_decl_38 (o.mat g)).map (algebraMap ℂ μ.M) =
      ∑ v, ψ (κ u v) • c.row (aux_sym_197 v) v.2
def auxDef_2714 (Q : ∀ {T : aux_sym_6157} {D : AuxStruct54} (_ : AuxNs895 T D) (m : T.aux_sym_6412) (_ : ℕ) (s : AuxNs38) (_ : Matrix (Fin s.N) (Fin D.n) ℂ) {K : AuxStruct76 D} {μ : aux_sym_601 K}
    (_ : T.F →+* μ.M), AuxStruct245 m s.m → aux_sym_7961.AuxNs165 μ s.m → Prop) : Prop := auxDef_11751 fun {_ D} o m => ∀ R s E₀ (K : AuxStruct76 D) (μ : aux_sym_601 K) ψ (a : AuxStruct245 m s.m)
  (c : aux_sym_7961.AuxNs165 μ s.m), aux_sym_10453 R o m → aux_sym_5171 D s E₀ → aux_decl_878 μ o m ψ → (∃ x, a.AuxStruct101 x) → (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) →
    (∀ x, a.AuxStruct101 x → c.aux_sym_8954 (o.pr x)) → Q o m R s E₀ ψ a c
def aux_sym_10825 (S : ∀ {T : aux_sym_6157}, T.aux_sym_6412 → ℕ → T.R → Prop) : Prop := auxDef_2714 fun {_ _} _ m R _ _ _ _ ψ a c => ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 →
  ∃ f, ψ f = aux_decl_156 c w b w' b' ∧ aux_sym_9773 (F R) m a (S m (F R)) f
def AuxNs222 (S : ∀ {T : aux_sym_6157}, T.aux_sym_6412 → ℕ → T.R → Prop) : Prop := auxDef_2714 fun {_ D} _ m R s E₀ _ μ ψ a c => ∀ l (H : aux_sym_7836.AuxNs4060 s.N l) ν 𝒬, MvpolyPrimeFinsetStruct R s H ν 𝒬 →
  ∀ (w : Fin s.N → List (Fin s.m)) (b : Fin s.N → Fin s.m), (∀ i, (w i).length ≤ 2) → ∀ Q ∈ 𝒬, ∀ e, ∃ f, aux_sym_9773 (F R) m a (S m (F R)) f ∧
    ψ f = (aux_sym_6682 (Int.castRingHom μ.M) (E₀.map (algebraMap ℂ μ.M) * (aux_sym_9261 D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ) Q).coeff e
def auxDef_3024 : Prop := aux_sym_10825 F (fun _ _ _ => True) ∧ AuxNs222 F fun _ _ _ => True
def auxDef_1719 : Prop := aux_sym_10825 F aux_sym_5458
def auxDef_579 : Prop := AuxNs222 F aux_sym_5458
def algHomOptionSumDef : Prop := auxDef_11751 fun {T D} o m => ∀ R s l (H : aux_sym_7836.AuxNs4060 s.N l) ν 𝒬 E₀ R' (q : Fin 2 → aux_sym_4014), aux_sym_10453 R o m → MvpolyPrimeFinsetStruct R s H ν 𝒬 → aux_sym_5171 D s E₀ →
  F R ≤ R' → (∀ i, aux_sym_1701 R' (q i)) → (∀ z, aux_sym_1701 (F R) z → aux_sym_10005 R' q z) → ∃ (r : ℕ) (a : Fin r → AuxStruct28 o m H 𝒬 E₀), (∀ x, D.aux_sym_3590 (o.pr x) → aux_sym_9507 x) ∧
    (∀ i j, aux_sym_10430 (a i) (a j)) ∧ (∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, aux_sym_5458 m (F R) (b j)) ∧ m.aux_sym_176 c ^ k = ∑ j, b j * (a j).u) ∧
    ∀ j, ↑(a j).cs = Set.range q ∧ ∃ ρ : Fin 2 ⊕ Option m.κ → (a j).A, mvpolyFinsetCoeffDef_7 (F R') ρ (a j).P 𝒬 ∧
      (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap aux_sym_4014 T.R (q i))) ∧ ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z ((a j).I 0))

section
variable (R : ℕ) {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424}
def AuxNs2430 {N : ℕ} (g : DerivationMatrixDetStruct C s K N) : Prop := ∃ (n : ℕ) (υ : Fin n → g.R) (ζ : 𝓞 K), aux_sym_5771 R υ ∧ aux_sym_9917 R ζ ∧ aux_sym_10005 R υ (g.o ζ) ∧ (∀ l, aux_sym_10005 R υ (g.f l)) ∧
  ∀ b, g.t b ∈ Set.range g.f ∧ (∀ i, aux_sym_10005 R υ (g.d b (υ i))) ∧ ∀ i, aux_sym_10005 R υ (g.A b i)
def optionDef_38 (W : aux_sym_1752 D C s K) : Prop := W.k ≤ R ∧ ∃ ζ, aux_sym_9917 R ζ ∧ ∀ j, (∀ b, ((W.P j).t b).1 ∈ Set.range (W.f (W.i j))) ∧
  ∃ ρ : Option (Fin (C.r 3)) → W.S j, (∀ i, (ρ i).1 = i.elim (W.κ ζ) (W.f (W.i j))) ∧ mvpolyIdealRingHomDef_9 1 R ρ (W.P j) W.𝒬
end
def ringHomPrimeDef : Prop := auxDef_11751 fun {T D} o m => ∀ (C : D.AuxNs171) ε R s l (H : aux_sym_7836.AuxNs4060 s.N l) ν 𝒬 E₀, Is o 1 C 3 m → AuxNs3532.aux_sym_9993 C o m ε →
  aux_sym_10453 R o m → MvpolyPrimeFinsetStruct R s H ν 𝒬 → aux_sym_5171 D s E₀ → aux_sym_1701 R (C.ζ 3) → ∃ R' ≤ F R, ∃ N₀ ≤ F R, R ≤ R' ∧ 0 < N₀ ∧ R.factorial ∣ N₀ ∧
    ∃ (W : aux_sym_1752 D C s (aux_sym_10787 R')) (ψ : W.F ≃+* T.F), optionDef_38 (F R) W ∧ aux_sym_5232 o m ε W ψ ∧
    (∀ p (v : AuxNs6498.aux_sym_360 p), p.Prime → ¬ p ∣ N₀ → ∀ a ∈ aux_sym_10787 R', v.V.valuation a < 1 → a / p ∈ v.V) ∧
    ∀ G : W.AuxNs5052 H N₀ → W.AuxNs5052 H N₀, aux_sym_6522 (G · |>.fin) ∧ aux_sym_6522 (G · |>.gen) ∧ aux_sym_6522 (G · |>.aux_sym_5928) ∧ aux_sym_6522 (G · |>.aux_sym_4369) ∧
      aux_sym_6522 (G · |>.aux_sym_7444) ∧ aux_sym_6522 (G · |>.fr) ∧ aux_sym_6522 (G · |>.aux_sym_8474) ∧ aux_sym_6522 (G · |>.hk)
def auxDef_3671 : Prop := aux_sym_2206.auxDef_8165 fun {_ C s _} W _ _ N => ∀ R, optionDef_38 R W → W.primeDef_54 N → ∃ 𝒢, W.ringHomDef_64 N 𝒢 ∧ AuxNs1678 C s 𝒢 ∧ ∀ g ∈ 𝒢, AuxNs2430 R g

end aux_sym_4729.C
