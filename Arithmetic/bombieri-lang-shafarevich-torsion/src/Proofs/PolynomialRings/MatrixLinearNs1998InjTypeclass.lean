import Proofs.PolynomialRings.PolynomialRingsNs1080Abs184

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs1080.MatrixLinearNs1998
open MvPolynomial
class InjTypeclass (T : Type) where
  cd : T → ℕ
  inj : Function.Injective cd
open InjTypeclass
instance : InjTypeclass Unit := ⟨fun _ => 0, fun _ _ _ => rfl⟩
instance : InjTypeclass ℕ := ⟨id, fun _ _ h => h⟩
instance : InjTypeclass ℤ := ⟨Encodable.encode, Encodable.encode_injective⟩
instance (n : ℕ) : InjTypeclass (Fin n) := ⟨Fin.val, Fin.val_injective⟩
instance (T : Type) [InjTypeclass T] : InjTypeclass (Option T) := ⟨fun o => Encodable.encode (o.map cd), Encodable.encode_injective.comp (Option.map_injective inj)⟩
instance (S T : Type) [InjTypeclass S] [InjTypeclass T] : InjTypeclass (S × T) := ⟨fun p => Encodable.encode (p.map cd cd), Encodable.encode_injective.comp (inj.prodMap inj)⟩
instance (S T : Type) [InjTypeclass S] [InjTypeclass T] : InjTypeclass (S ⊕ T) := ⟨fun p => Encodable.encode (p.map cd cd), Encodable.encode_injective.comp (inj.sumMap inj)⟩
instance (n : ℕ) (T : Type) [InjTypeclass T] : InjTypeclass (Fin n → T) := ⟨fun x => Encodable.encode (List.ofFn (cd ∘ x)), fun _ _ h => inj.comp_left (List.ofFn_injective (Encodable.encode_injective h))⟩
def coreArithmeticDef_1216 (t u : ℕ → ℂ) (n : ℕ) : ℂ := if n % 2 = 0 then t (n / 2) else u (n / 2)
structure PolynomialRingsStruct2 where
  G : (ℕ → (ℕ → ℂ) → Prop) → Prop
  add : G fun _ t => t 0 = t 1 + t 2
  mul : G fun _ t => t 0 = t 1 * t 2
  nat : ∀ p, PrimrecPred p → G fun k _ => p k
  not : ∀ P, G P → G fun k t => ¬ P k t
  and : ∀ P Q, G P → G Q → G fun k t => P k t ∧ Q k t
  core_arithmetic_eq_lem_22754 : ∀ P (g : ℕ → ℕ) (v : ℕ → ℕ → ℕ), G P → Primrec g → Primrec₂ v → G fun k t => P (g k) (t ∘ v k)
  core_arithmetic_lt_lem_330 : ∀ P (b : ℕ → ℕ), G P → Primrec b → G fun k t => ∀ n < b k, P (k.pair n) t
  all : ∀ P (b : ℕ → ℕ), G P → Primrec b → G fun k t => ∀ u : ℕ → ℂ, (∀ n, b k ≤ n → u n = 0) → P k (coreArithmeticDef_1216 t u)
  search : ∀ P, G P → (∀ k t, ∃ N, P (Nat.pair k N) t) → ∃ g : ℕ → ℕ, Computable g ∧ ∀ k t, ∃ N ≤ g k, P (Nat.pair k N) t
def IsPolynomialRingsEqPred1598 : Prop := Nonempty PolynomialRingsStruct2
def IsPolynomialRingsEqPred522 : Prop := PolynomialRingsNs1080.IsComputableAbsExistsPred → IsPolynomialRingsEqPred1598
structure CoreArithmeticNs2664 where
  L : PolynomialRingsStruct2
  α : Type
  enc : α → ℕ
  arr : α → ℕ → ℂ
abbrev top (L : PolynomialRingsStruct2) : CoreArithmeticNs2664 := ⟨L, ℕ × (ℕ → ℂ), Prod.fst, Prod.snd⟩
section
variable (Γ : CoreArithmeticNs2664) (ι : Γ.α → Type) [∀ a, InjTypeclass (ι a)]
abbrev CoreArithmeticNs2664.primeDef_258 : CoreArithmeticNs2664 := ⟨Γ.L, Σ a, ι a, fun z => (Γ.enc z.1).pair (cd z.2), fun z => Γ.arr z.1⟩
abbrev CoreArithmeticNs2664.polynomialRingsDef_562 : CoreArithmeticNs2664 := ⟨Γ.L, Σ a, ι a → ℂ, fun z => Γ.enc z.1, fun z => coreArithmeticDef_1216 (Γ.arr z.1) (Function.extend cd z.2 0)⟩
def PolynomialRingsNs1076 (P : Γ.α → Prop) : Prop := ∃ P', Γ.L.G P' ∧ ∀ a, P a ↔ P' (Γ.enc a) (Γ.arr a)
def WittSubspaceNs282 (F : Γ.α → ℂ) : Prop := PolynomialRingsNs1076 (Γ.polynomialRingsDef_562 fun _ => Unit) fun z => z.2 () = F z.1
def SchemesCurvesNs588 : Prop := ∃ (b : ℕ → ℕ) (m : ℕ → ℕ → Prop), Primrec b ∧ PrimrecRel m ∧ ∀ a, (∀ i : ι a, cd i < b (Γ.enc a)) ∧ ∀ n, m (Γ.enc a) n ↔ ∃ i : ι a, cd i = n
variable {ι}
def PolynomialRingsNs280 (v : ∀ a, ι a) : Prop := ∃ g : ℕ → ℕ, Primrec g ∧ ∀ a, cd (v a) = g (Γ.enc a)
abbrev PolynomialRingsNs1072 (v : Γ.α → ℕ) : Prop := PolynomialRingsNs280 Γ v
def CoreArithmeticInjNs2 (p : Γ.α → Prop) : Prop := ∃ q : ℕ → Prop, PrimrecPred q ∧ ∀ a, p a ↔ q (Γ.enc a)
abbrev IsPolynomialRingsEqPred490 (x : ∀ a, ι a → ℂ) : Prop := WittSubspaceNs282 (Γ.primeDef_258 ι) fun z => x z.1 z.2
abbrev AbelianHeightsNs16 (S : ∀ a, Set (ι a → ℂ)) : Prop := PolynomialRingsNs1076 (Γ.polynomialRingsDef_562 ι) fun z => z.2 ∈ S z.1
def CoreArithmeticNs1462 (P : ∀ a, MvPolynomial (ι a) ℂ) : Prop := (∃ N, PolynomialRingsNs1072 Γ N ∧ ∀ a, (P a).totalDegree ≤ N a) ∧ WittSubspaceNs282 (Γ.polynomialRingsDef_562 ι) fun z => eval z.2 (P z.1)
def ArtinGaloisNs82 (Δ : CoreArithmeticNs2664) (σ : Δ.α → Γ.α) : Prop := Δ.L = Γ.L ∧ PolynomialRingsNs1072 Δ (Γ.enc ∘ σ) ∧ ∃ v, Primrec₂ v ∧ ∀ b, Γ.arr (σ b) = Δ.arr b ∘ v (Δ.enc b)
end
def mvpolyPolySumDef_2 {ι : Type} [Fintype ι] {N : ℕ} (c : (Fin N → Option ι) → ℂ) : MvPolynomial ι ℂ := ∑ w, C (c w) * ∏ j, (w j).elim 1 X
def mvpoly_poly_tot_deg_le_lem_236 {ι : Type} [InjTypeclass ι] (A : ℕ) (i : ι) : ℤ := (Denumerable.ofNat (List ℤ) A).getD (cd i) 0
def IsPolynomialRingsEqPred724 (Φ : ∀ (Γ : CoreArithmeticNs2664) (ι : Γ.α → Type) [∀ a, InjTypeclass (ι a)], Prop) : Prop := ∀ (Γ : CoreArithmeticNs2664) (ι : Γ.α → Type) [∀ a, InjTypeclass (ι a)], Φ Γ ι
def IsPolynomialRingsEqPred1400 (Φ : ∀ (Γ : CoreArithmeticNs2664) (ι : Γ.α → Type) [∀ a, InjTypeclass (ι a)] [∀ a, Fintype (ι a)], Prop) : Prop :=
  ∀ (Γ : CoreArithmeticNs2664) (ι : Γ.α → Type) [∀ a, InjTypeclass (ι a)] [∀ a, Fintype (ι a)], SchemesCurvesNs588 Γ ι → Φ Γ ι

def IsPolynomialRingsEqPred1008 : Prop := IsPolynomialRingsEqPred724 fun Γ ι => ArtinGaloisNs82 Γ Γ id ∧ ArtinGaloisNs82 Γ (Γ.primeDef_258 ι) Sigma.fst ∧ ArtinGaloisNs82 Γ (Γ.polynomialRingsDef_562 ι) Sigma.fst ∧ (PolynomialRingsNs280 (Γ.primeDef_258 ι) fun z => z.2) ∧ (IsPolynomialRingsEqPred490 (Γ.polynomialRingsDef_562 ι) fun z => z.2) ∧
  ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → (∀ Θ τ, ArtinGaloisNs82 Δ Θ τ → ArtinGaloisNs82 Γ Θ (σ ∘ τ)) ∧ (∀ v : ∀ b, ι (σ b), PolynomialRingsNs280 Δ v → ArtinGaloisNs82 (Γ.primeDef_258 ι) Δ fun b => ⟨σ b, v b⟩) ∧
    (ArtinGaloisNs82 (Γ.polynomialRingsDef_562 ι) (Δ.polynomialRingsDef_562 fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩) ∧ (∀ P, PolynomialRingsNs1076 Γ P → PolynomialRingsNs1076 Δ fun b => P (σ b)) ∧ (∀ F, WittSubspaceNs282 Γ F → WittSubspaceNs282 Δ fun b => F (σ b)) ∧ (∀ p, CoreArithmeticInjNs2 Γ p → CoreArithmeticInjNs2 Δ fun b => p (σ b)) ∧
    (SchemesCurvesNs588 Γ ι → SchemesCurvesNs588 Δ fun b => ι (σ b)) ∧ (∀ v : ∀ a, ι a, PolynomialRingsNs280 Γ v → PolynomialRingsNs280 Δ fun b => v (σ b)) ∧ ∀ P : ∀ a, MvPolynomial (ι a) ℂ, CoreArithmeticNs1462 Γ P → CoreArithmeticNs1462 Δ fun b => P (σ b)
def IsPolynomialRingsEqPred162 : Prop := (∀ Γ P Q, PolynomialRingsNs1076 Γ P → (PolynomialRingsNs1076 Γ fun a => ¬ P a) ∧ (PolynomialRingsNs1076 Γ Q → PolynomialRingsNs1076 Γ fun a => P a ∧ Q a)) ∧ (∀ Γ p, CoreArithmeticInjNs2 Γ p → PolynomialRingsNs1076 Γ p) ∧ IsPolynomialRingsEqPred1400 fun Γ ι =>
  (∀ P : ∀ a, ι a → Prop, (PolynomialRingsNs1076 (Γ.primeDef_258 ι) fun z => P z.1 z.2) → PolynomialRingsNs1076 Γ fun a => ∀ i, P a i) ∧ ∀ P : ∀ a, (ι a → ℂ) → Prop, (PolynomialRingsNs1076 (Γ.polynomialRingsDef_562 ι) fun z => P z.1 z.2) →
    (PolynomialRingsNs1076 Γ fun a => ∀ x, P a x) ∧ ∀ x, IsPolynomialRingsEqPred490 Γ x → PolynomialRingsNs1076 Γ fun a => P a (x a)
def IsPolynomialRingsIffPred30 : Prop := IsPolynomialRingsEqPred724 fun Γ ι => ∀ (κ : Γ.α → Type) [∀ a, InjTypeclass (κ a)] (n : Γ.α → ℕ), SchemesCurvesNs588 Γ (fun _ => Unit) ∧ (PolynomialRingsNs1072 Γ n → SchemesCurvesNs588 Γ fun a => Fin (n a)) ∧
  (SchemesCurvesNs588 Γ ι → (SchemesCurvesNs588 Γ fun a => Option (ι a)) ∧ (PolynomialRingsNs1072 Γ n → SchemesCurvesNs588 Γ fun a => Fin (n a) → ι a) ∧ (SchemesCurvesNs588 Γ κ → (SchemesCurvesNs588 Γ fun a => ι a × κ a) ∧ SchemesCurvesNs588 Γ fun a => ι a ⊕ κ a)) ∧
  (∀ v : ∀ a, Fin (n a), PolynomialRingsNs280 Γ v ↔ PolynomialRingsNs1072 Γ fun a => (v a).1) ∧ (∀ v : ∀ a, ι a × κ a, PolynomialRingsNs280 Γ v ↔ (PolynomialRingsNs280 Γ fun a => (v a).1) ∧ PolynomialRingsNs280 Γ fun a => (v a).2) ∧
  (∀ (w : ∀ a, Fin (n a) → ι a) i, PolynomialRingsNs280 Γ w → PolynomialRingsNs280 Γ i → PolynomialRingsNs280 Γ fun a => w a (i a)) ∧ (∀ v : ∀ a, ι a, PolynomialRingsNs280 Γ v → (PolynomialRingsNs280 Γ fun a => some (v a)) ∧ (PolynomialRingsNs280 Γ fun a => (.inl (v a) : ι a ⊕ κ a)) ∧ (PolynomialRingsNs280 Γ fun a => (.inr (v a) : κ a ⊕ ι a)) ∧ (∀ v', PolynomialRingsNs280 Γ v' → CoreArithmeticInjNs2 Γ fun a => v a = v' a) ∧
    ∀ A, PolynomialRingsNs1072 Γ A → PolynomialRingsNs280 Γ fun a => mvpoly_poly_tot_deg_le_lem_236 (A a) (v a)) ∧ PolynomialRingsNs280 Γ fun a => (none : Option (ι a))
def CoreArithmeticNs938 : Prop := (∀ (Γ : CoreArithmeticNs2664) u v, PolynomialRingsNs1072 Γ u → PolynomialRingsNs1072 Γ v → (∀ g : ℕ → ℕ → ℕ, Primrec₂ g → PolynomialRingsNs1072 Γ fun a => g (u a) (v a)) ∧ (PolynomialRingsNs1072 Γ fun a => u a ^ v a) ∧ (PolynomialRingsNs280 Γ fun a => (u a : ℤ)) ∧
    ∀ p, PrimrecRel p → CoreArithmeticInjNs2 Γ fun a => p (u a) (v a)) ∧ (∀ (Γ : CoreArithmeticNs2664) (z : Γ.α → ℤ), PolynomialRingsNs280 Γ z → PolynomialRingsNs1072 Γ fun a => (z a).natAbs) ∧
  (∀ Γ p q, CoreArithmeticInjNs2 Γ p → (CoreArithmeticInjNs2 Γ fun a => ¬ p a) ∧ (CoreArithmeticInjNs2 Γ q → CoreArithmeticInjNs2 Γ fun a => p a ∧ q a) ∧ ∀ [DecidablePred p], PolynomialRingsNs1072 Γ fun a => if p a then 1 else 0) ∧ (∀ Γ, PolynomialRingsNs1072 Γ Γ.enc) ∧ IsPolynomialRingsEqPred1400 fun Γ ι =>
    (∀ g : ∀ a, ι a → ℕ, (PolynomialRingsNs1072 (Γ.primeDef_258 ι) fun z => g z.1 z.2) → PolynomialRingsNs1072 Γ fun a => ∑ i, g a i) ∧ ∀ p : ∀ a, ι a → Prop, (CoreArithmeticInjNs2 (Γ.primeDef_258 ι) fun z => p z.1 z.2) → CoreArithmeticInjNs2 Γ fun a => ∀ i, p a i
def IsSumProdEqPred4 : Prop := (∀ Γ F G, WittSubspaceNs282 Γ F → WittSubspaceNs282 Γ G → (PolynomialRingsNs1076 Γ fun a => F a = G a) ∧ (WittSubspaceNs282 Γ fun a => F a + G a) ∧ (WittSubspaceNs282 Γ fun a => F a * G a) ∧ (WittSubspaceNs282 Γ fun a => F a - G a) ∧
    (∀ n, PolynomialRingsNs1072 Γ n → WittSubspaceNs282 Γ fun a => F a ^ n a) ∧ ∀ p [DecidablePred p], PolynomialRingsNs1076 Γ p → WittSubspaceNs282 Γ fun a => if p a then F a else G a) ∧ (∀ (Γ : CoreArithmeticNs2664) (z : Γ.α → ℤ), PolynomialRingsNs280 Γ z → WittSubspaceNs282 Γ fun a => z a) ∧
  (∀ (Γ : CoreArithmeticNs2664) n, PolynomialRingsNs1072 Γ n → WittSubspaceNs282 Γ fun a => Γ.arr a (n a)) ∧ IsPolynomialRingsEqPred1400 fun Γ ι => ∀ x : ∀ a, ι a → ℂ, IsPolynomialRingsEqPred490 Γ x → (WittSubspaceNs282 Γ fun a => ∑ i, x a i) ∧ (WittSubspaceNs282 Γ fun a => ∏ i, x a i) ∧ (IsPolynomialRingsEqPred490 Γ fun a (o : Option (ι a)) => o.elim 1 (x a)) ∧
    (∀ (κ : Γ.α → Type) [∀ a, InjTypeclass (κ a)] (y : ∀ a, κ a → ℂ), IsPolynomialRingsEqPred490 Γ y → IsPolynomialRingsEqPred490 Γ fun a => Sum.elim (x a) (y a)) ∧
    (∀ F : ∀ a, (ι a → ℂ) → ℂ, (WittSubspaceNs282 (Γ.polynomialRingsDef_562 ι) fun z => F z.1 z.2) → WittSubspaceNs282 Γ fun a => F a (x a)) ∧
      ∀ (φ : ∀ a, (ι a → ℂ) → ι a → ℂ) n, (IsPolynomialRingsEqPred490 (Γ.polynomialRingsDef_562 ι) fun z => φ z.1 z.2) → PolynomialRingsNs1072 Γ n → IsPolynomialRingsEqPred490 Γ fun a => (φ a)^[n a] (x a)
def IsPolynomialRingsExistsPred34 : Prop := IsPolynomialRingsEqPred1400 fun Γ ι => ∀ N, PolynomialRingsNs1072 Γ N → (∀ P : Γ.α → ℕ → Prop, (PolynomialRingsNs1076 (Γ.primeDef_258 fun _ => ℕ) fun z => P z.1 z.2) → PolynomialRingsNs1076 Γ fun a => ∃ n ≤ N a, P a n) ∧
  ∀ P : ∀ a, (ι a → ℤ) → Prop, (PolynomialRingsNs1076 (Γ.primeDef_258 fun _ => ℕ) fun z => P z.1 (mvpoly_poly_tot_deg_le_lem_236 z.2)) → PolynomialRingsNs1076 Γ fun a => ∃ c : ι a → ℤ, (∀ i, (c i).natAbs ≤ N a) ∧ P a c
def IsMvpolyPolyDerivIffPred2 : Prop := IsPolynomialRingsEqPred1400 fun Γ ι => (∀ N, PolynomialRingsNs1072 Γ N → (∀ a (R : MvPolynomial (ι a) ℂ), R.totalDegree ≤ N a ↔ ∃ c : (Fin (N a) → _) → ℂ, R = mvpolyPolySumDef_2 c) ∧
    (∀ c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ, IsPolynomialRingsEqPred490 Γ c → CoreArithmeticNs1462 Γ fun a => mvpolyPolySumDef_2 (c a)) ∧ ∀ a (T : Set (MvPolynomial (ι a) ℂ)), (∀ A ∈ T, A.totalDegree ≤ N a) →
      ∃ c : (Fin (N a) → Option (ι a)) × (Fin (N a) → Option (ι a)) → ℂ, ∀ x, (∀ A ∈ T, eval x A = 0) ↔ ∀ w, eval x (mvpolyPolySumDef_2 fun w' => c (w, w')) = 0) ∧
  ∀ P : ∀ a, MvPolynomial (ι a) ℂ, CoreArithmeticNs1462 Γ P → (∀ i, PolynomialRingsNs280 Γ i → CoreArithmeticNs1462 Γ fun a => pderiv (i a) (P a)) ∧ (AbelianHeightsNs16 Γ fun a => {u : Unit → ℂ | ∃ m, (P a).coeff m = u ()}) ∧ PolynomialRingsNs1076 Γ fun a => Irreducible (P a)
def IsComputableMonoExistsPred4 : Prop := ∀ (L : PolynomialRingsStruct2) (P : ℕ × (ℕ → ℂ) → ℕ → Prop) (b : ℕ → ℕ), Primrec b → (PolynomialRingsNs1076 ((top L).primeDef_258 fun _ => ℕ) fun z => P z.1 z.2) → (∀ a, Monotone (P a) ∧ ∃ N, P a N) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k a, a.1 ≤ b k → P a (G k)

structure ArtinGaloisNs206 : Prop where
  mor : IsPolynomialRingsEqPred1008
  core_arithmetic_eq_lem_18562 : IsPolynomialRingsEqPred162
  core_arithmetic_eq_lem_18274 : IsPolynomialRingsIffPred30
  num : CoreArithmeticNs938
  core_arithmetic_eq_lem_20320 : IsSumProdEqPred4
  bdd : IsPolynomialRingsExistsPred34
  matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2

end PolynomialRingsNs1080.MatrixLinearNs1998
