import Proofs.MvPolynomial.MvpolyComplexComputable4

set_option autoImplicit false
noncomputable section
namespace aux_sym_4970.AuxStruct245
open MvPolynomial
class aux_decl_845 (T : Type) where
  cd : T → ℕ
  inj : Function.Injective cd
open aux_decl_845
instance : aux_decl_845 Unit := ⟨fun _ => 0, fun _ _ _ => rfl⟩
instance : aux_decl_845 ℕ := ⟨id, fun _ _ h => h⟩
instance : aux_decl_845 ℤ := ⟨Encodable.encode, Encodable.encode_injective⟩
instance (n : ℕ) : aux_decl_845 (Fin n) := ⟨Fin.val, Fin.val_injective⟩
instance (T : Type) [aux_decl_845 T] : aux_decl_845 (Option T) := ⟨fun o => Encodable.encode (o.map cd), Encodable.encode_injective.comp (Option.map_injective inj)⟩
instance (S T : Type) [aux_decl_845 S] [aux_decl_845 T] : aux_decl_845 (S × T) := ⟨fun p => Encodable.encode (p.map cd cd), Encodable.encode_injective.comp (inj.prodMap inj)⟩
instance (S T : Type) [aux_decl_845 S] [aux_decl_845 T] : aux_decl_845 (S ⊕ T) := ⟨fun p => Encodable.encode (p.map cd cd), Encodable.encode_injective.comp (inj.sumMap inj)⟩
instance (n : ℕ) (T : Type) [aux_decl_845 T] : aux_decl_845 (Fin n → T) := ⟨fun x => Encodable.encode (List.ofFn (cd ∘ x)), fun _ _ h => inj.comp_left (List.ofFn_injective (Encodable.encode_injective h))⟩
def aux_sym_4646 (t u : ℕ → ℂ) (n : ℕ) : ℂ := if n % 2 = 0 then t (n / 2) else u (n / 2)
structure ComplexComputableStruct where
  G : (ℕ → (ℕ → ℂ) → Prop) → Prop
  add : G fun _ t => t 0 = t 1 + t 2
  mul : G fun _ t => t 0 = t 1 * t 2
  nat : ∀ p, PrimrecPred p → G fun k _ => p k
  not : ∀ P, G P → G fun k t => ¬ P k t
  and : ∀ P Q, G P → G Q → G fun k t => P k t ∧ Q k t
  aux_sym_9758 : ∀ P (g : ℕ → ℕ) (v : ℕ → ℕ → ℕ), G P → Primrec g → Primrec₂ v → G fun k t => P (g k) (t ∘ v k)
  aux_sym_4440 : ∀ P (b : ℕ → ℕ), G P → Primrec b → G fun k t => ∀ n < b k, P (k.pair n) t
  all : ∀ P (b : ℕ → ℕ), G P → Primrec b → G fun k t => ∀ u : ℕ → ℂ, (∀ n, b k ≤ n → u n = 0) → P k (aux_sym_4646 t u)
  search : ∀ P, G P → (∀ k t, ∃ N, P (Nat.pair k N) t) → ∃ g : ℕ → ℕ, Computable g ∧ ∀ k t, ∃ N ≤ g k, P (Nat.pair k N) t
def auxDef_13449 : Prop := Nonempty ComplexComputableStruct
def auxDef_4867 : Prop := aux_sym_4970.computableDef_188 → auxDef_13449
structure AuxStruct232 where
  L : ComplexComputableStruct
  α : Type
  enc : α → ℕ
  arr : α → ℕ → ℂ
abbrev top (L : ComplexComputableStruct) : AuxStruct232 := ⟨L, ℕ × (ℕ → ℂ), Prod.fst, Prod.snd⟩
section
variable (Γ : AuxStruct232) (ι : Γ.α → Type) [∀ a, aux_decl_845 (ι a)]
abbrev AuxStruct232.aux_sym_9982 : AuxStruct232 := ⟨Γ.L, Σ a, ι a, fun z => (Γ.enc z.1).pair (cd z.2), fun z => Γ.arr z.1⟩
abbrev AuxStruct232.aux_sym_5049 : AuxStruct232 := ⟨Γ.L, Σ a, ι a → ℂ, fun z => Γ.enc z.1, fun z => aux_sym_4646 (Γ.arr z.1) (Function.extend cd z.2 0)⟩
def aux_sym_4950 (P : Γ.α → Prop) : Prop := ∃ P', Γ.L.G P' ∧ ∀ a, P a ↔ P' (Γ.enc a) (Γ.arr a)
def aux_sym_2464 (F : Γ.α → ℂ) : Prop := aux_sym_4950 (Γ.aux_sym_5049 fun _ => Unit) fun z => z.2 () = F z.1
def aux_sym_6522 : Prop := ∃ (b : ℕ → ℕ) (m : ℕ → ℕ → Prop), Primrec b ∧ PrimrecRel m ∧ ∀ a, (∀ i : ι a, cd i < b (Γ.enc a)) ∧ ∀ n, m (Γ.enc a) n ↔ ∃ i : ι a, cd i = n
variable {ι}
def AuxStruct54 (v : ∀ a, ι a) : Prop := ∃ g : ℕ → ℕ, Primrec g ∧ ∀ a, cd (v a) = g (Γ.enc a)
abbrev aux_sym_4937 (v : Γ.α → ℕ) : Prop := AuxStruct54 Γ v
def aux_sym_7730 (p : Γ.α → Prop) : Prop := ∃ q : ℕ → Prop, PrimrecPred q ∧ ∀ a, p a ↔ q (Γ.enc a)
abbrev aux_sym_3583 (x : ∀ a, ι a → ℂ) : Prop := aux_sym_2464 (Γ.aux_sym_9982 ι) fun z => x z.1 z.2
abbrev AuxStruct23 (S : ∀ a, Set (ι a → ℂ)) : Prop := aux_sym_4950 (Γ.aux_sym_5049 ι) fun z => z.2 ∈ S z.1
def aux_sym_3715 (P : ∀ a, MvPolynomial (ι a) ℂ) : Prop := (∃ N, aux_sym_4937 Γ N ∧ ∀ a, (P a).totalDegree ≤ N a) ∧ aux_sym_2464 (Γ.aux_sym_5049 ι) fun z => eval z.2 (P z.1)
def aux_sym_328 (Δ : AuxStruct232) (σ : Δ.α → Γ.α) : Prop := Δ.L = Γ.L ∧ aux_sym_4937 Δ (Γ.enc ∘ σ) ∧ ∃ v, Primrec₂ v ∧ ∀ b, Γ.arr (σ b) = Δ.arr b ∘ v (Δ.enc b)
end
def aux_decl_339 {ι : Type} [Fintype ι] {N : ℕ} (c : (Fin N → Option ι) → ℂ) : MvPolynomial ι ℂ := ∑ w, C (c w) * ∏ j, (w j).elim 1 X
def aux_sym_9322 {ι : Type} [aux_decl_845 ι] (A : ℕ) (i : ι) : ℤ := (Denumerable.ofNat (List ℤ) A).getD (cd i) 0
def auxDef_6553 (Φ : ∀ (Γ : AuxStruct232) (ι : Γ.α → Type) [∀ a, aux_decl_845 (ι a)], Prop) : Prop := ∀ (Γ : AuxStruct232) (ι : Γ.α → Type) [∀ a, aux_decl_845 (ι a)], Φ Γ ι
def auxDef_11751 (Φ : ∀ (Γ : AuxStruct232) (ι : Γ.α → Type) [∀ a, aux_decl_845 (ι a)] [∀ a, Fintype (ι a)], Prop) : Prop :=
  ∀ (Γ : AuxStruct232) (ι : Γ.α → Type) [∀ a, aux_decl_845 (ι a)] [∀ a, Fintype (ι a)], aux_sym_6522 Γ ι → Φ Γ ι

def mvpolyComplexDef_18 : Prop := auxDef_6553 fun Γ ι => aux_sym_328 Γ Γ id ∧ aux_sym_328 Γ (Γ.aux_sym_9982 ι) Sigma.fst ∧ aux_sym_328 Γ (Γ.aux_sym_5049 ι) Sigma.fst ∧ (AuxStruct54 (Γ.aux_sym_9982 ι) fun z => z.2) ∧ (aux_sym_3583 (Γ.aux_sym_5049 ι) fun z => z.2) ∧
  ∀ Δ σ, aux_sym_328 Γ Δ σ → (∀ Θ τ, aux_sym_328 Δ Θ τ → aux_sym_328 Γ Θ (σ ∘ τ)) ∧ (∀ v : ∀ b, ι (σ b), AuxStruct54 Δ v → aux_sym_328 (Γ.aux_sym_9982 ι) Δ fun b => ⟨σ b, v b⟩) ∧
    (aux_sym_328 (Γ.aux_sym_5049 ι) (Δ.aux_sym_5049 fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩) ∧ (∀ P, aux_sym_4950 Γ P → aux_sym_4950 Δ fun b => P (σ b)) ∧ (∀ F, aux_sym_2464 Γ F → aux_sym_2464 Δ fun b => F (σ b)) ∧ (∀ p, aux_sym_7730 Γ p → aux_sym_7730 Δ fun b => p (σ b)) ∧
    (aux_sym_6522 Γ ι → aux_sym_6522 Δ fun b => ι (σ b)) ∧ (∀ v : ∀ a, ι a, AuxStruct54 Γ v → AuxStruct54 Δ fun b => v (σ b)) ∧ ∀ P : ∀ a, MvPolynomial (ι a) ℂ, aux_sym_3715 Γ P → aux_sym_3715 Δ fun b => P (σ b)
def auxDef_1853 : Prop := (∀ Γ P Q, aux_sym_4950 Γ P → (aux_sym_4950 Γ fun a => ¬ P a) ∧ (aux_sym_4950 Γ Q → aux_sym_4950 Γ fun a => P a ∧ Q a)) ∧ (∀ Γ p, aux_sym_7730 Γ p → aux_sym_4950 Γ p) ∧ auxDef_11751 fun Γ ι =>
  (∀ P : ∀ a, ι a → Prop, (aux_sym_4950 (Γ.aux_sym_9982 ι) fun z => P z.1 z.2) → aux_sym_4950 Γ fun a => ∀ i, P a i) ∧ ∀ P : ∀ a, (ι a → ℂ) → Prop, (aux_sym_4950 (Γ.aux_sym_5049 ι) fun z => P z.1 z.2) →
    (aux_sym_4950 Γ fun a => ∀ x, P a x) ∧ ∀ x, aux_sym_3583 Γ x → aux_sym_4950 Γ fun a => P a (x a)
def auxDef_7525 : Prop := auxDef_6553 fun Γ ι => ∀ (κ : Γ.α → Type) [∀ a, aux_decl_845 (κ a)] (n : Γ.α → ℕ), aux_sym_6522 Γ (fun _ => Unit) ∧ (aux_sym_4937 Γ n → aux_sym_6522 Γ fun a => Fin (n a)) ∧
  (aux_sym_6522 Γ ι → (aux_sym_6522 Γ fun a => Option (ι a)) ∧ (aux_sym_4937 Γ n → aux_sym_6522 Γ fun a => Fin (n a) → ι a) ∧ (aux_sym_6522 Γ κ → (aux_sym_6522 Γ fun a => ι a × κ a) ∧ aux_sym_6522 Γ fun a => ι a ⊕ κ a)) ∧
  (∀ v : ∀ a, Fin (n a), AuxStruct54 Γ v ↔ aux_sym_4937 Γ fun a => (v a).1) ∧ (∀ v : ∀ a, ι a × κ a, AuxStruct54 Γ v ↔ (AuxStruct54 Γ fun a => (v a).1) ∧ AuxStruct54 Γ fun a => (v a).2) ∧
  (∀ (w : ∀ a, Fin (n a) → ι a) i, AuxStruct54 Γ w → AuxStruct54 Γ i → AuxStruct54 Γ fun a => w a (i a)) ∧ (∀ v : ∀ a, ι a, AuxStruct54 Γ v → (AuxStruct54 Γ fun a => some (v a)) ∧ (AuxStruct54 Γ fun a => (.inl (v a) : ι a ⊕ κ a)) ∧ (AuxStruct54 Γ fun a => (.inr (v a) : κ a ⊕ ι a)) ∧ (∀ v', AuxStruct54 Γ v' → aux_sym_7730 Γ fun a => v a = v' a) ∧
    ∀ A, aux_sym_4937 Γ A → AuxStruct54 Γ fun a => aux_sym_9322 (A a) (v a)) ∧ AuxStruct54 Γ fun a => (none : Option (ι a))
def AuxNs1720 : Prop := (∀ (Γ : AuxStruct232) u v, aux_sym_4937 Γ u → aux_sym_4937 Γ v → (∀ g : ℕ → ℕ → ℕ, Primrec₂ g → aux_sym_4937 Γ fun a => g (u a) (v a)) ∧ (aux_sym_4937 Γ fun a => u a ^ v a) ∧ (AuxStruct54 Γ fun a => (u a : ℤ)) ∧
    ∀ p, PrimrecRel p → aux_sym_7730 Γ fun a => p (u a) (v a)) ∧ (∀ (Γ : AuxStruct232) (z : Γ.α → ℤ), AuxStruct54 Γ z → aux_sym_4937 Γ fun a => (z a).natAbs) ∧
  (∀ Γ p q, aux_sym_7730 Γ p → (aux_sym_7730 Γ fun a => ¬ p a) ∧ (aux_sym_7730 Γ q → aux_sym_7730 Γ fun a => p a ∧ q a) ∧ ∀ [DecidablePred p], aux_sym_4937 Γ fun a => if p a then 1 else 0) ∧ (∀ Γ, aux_sym_4937 Γ Γ.enc) ∧ auxDef_11751 fun Γ ι =>
    (∀ g : ∀ a, ι a → ℕ, (aux_sym_4937 (Γ.aux_sym_9982 ι) fun z => g z.1 z.2) → aux_sym_4937 Γ fun a => ∑ i, g a i) ∧ ∀ p : ∀ a, ι a → Prop, (aux_sym_7730 (Γ.aux_sym_9982 ι) fun z => p z.1 z.2) → aux_sym_7730 Γ fun a => ∀ i, p a i
def complexOptionSumDef_4 : Prop := (∀ Γ F G, aux_sym_2464 Γ F → aux_sym_2464 Γ G → (aux_sym_4950 Γ fun a => F a = G a) ∧ (aux_sym_2464 Γ fun a => F a + G a) ∧ (aux_sym_2464 Γ fun a => F a * G a) ∧ (aux_sym_2464 Γ fun a => F a - G a) ∧
    (∀ n, aux_sym_4937 Γ n → aux_sym_2464 Γ fun a => F a ^ n a) ∧ ∀ p [DecidablePred p], aux_sym_4950 Γ p → aux_sym_2464 Γ fun a => if p a then F a else G a) ∧ (∀ (Γ : AuxStruct232) (z : Γ.α → ℤ), AuxStruct54 Γ z → aux_sym_2464 Γ fun a => z a) ∧
  (∀ (Γ : AuxStruct232) n, aux_sym_4937 Γ n → aux_sym_2464 Γ fun a => Γ.arr a (n a)) ∧ auxDef_11751 fun Γ ι => ∀ x : ∀ a, ι a → ℂ, aux_sym_3583 Γ x → (aux_sym_2464 Γ fun a => ∑ i, x a i) ∧ (aux_sym_2464 Γ fun a => ∏ i, x a i) ∧ (aux_sym_3583 Γ fun a (o : Option (ι a)) => o.elim 1 (x a)) ∧
    (∀ (κ : Γ.α → Type) [∀ a, aux_decl_845 (κ a)] (y : ∀ a, κ a → ℂ), aux_sym_3583 Γ y → aux_sym_3583 Γ fun a => Sum.elim (x a) (y a)) ∧
    (∀ F : ∀ a, (ι a → ℂ) → ℂ, (aux_sym_2464 (Γ.aux_sym_5049 ι) fun z => F z.1 z.2) → aux_sym_2464 Γ fun a => F a (x a)) ∧
      ∀ (φ : ∀ a, (ι a → ℂ) → ι a → ℂ) n, (aux_sym_3583 (Γ.aux_sym_5049 ι) fun z => φ z.1 z.2) → aux_sym_4937 Γ n → aux_sym_3583 Γ fun a => (φ a)^[n a] (x a)
def auxDef_691 : Prop := auxDef_11751 fun Γ ι => ∀ N, aux_sym_4937 Γ N → (∀ P : Γ.α → ℕ → Prop, (aux_sym_4950 (Γ.aux_sym_9982 fun _ => ℕ) fun z => P z.1 z.2) → aux_sym_4950 Γ fun a => ∃ n ≤ N a, P a n) ∧
  ∀ P : ∀ a, (ι a → ℤ) → Prop, (aux_sym_4950 (Γ.aux_sym_9982 fun _ => ℕ) fun z => P z.1 (aux_sym_9322 z.2)) → aux_sym_4950 Γ fun a => ∃ c : ι a → ℤ, (∀ i, (c i).natAbs ≤ N a) ∧ P a c
def auxDef_4762 : Prop := auxDef_11751 fun Γ ι => (∀ N, aux_sym_4937 Γ N → (∀ a (R : MvPolynomial (ι a) ℂ), R.totalDegree ≤ N a ↔ ∃ c : (Fin (N a) → _) → ℂ, R = aux_decl_339 c) ∧
    (∀ c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ, aux_sym_3583 Γ c → aux_sym_3715 Γ fun a => aux_decl_339 (c a)) ∧ ∀ a (T : Set (MvPolynomial (ι a) ℂ)), (∀ A ∈ T, A.totalDegree ≤ N a) →
      ∃ c : (Fin (N a) → Option (ι a)) × (Fin (N a) → Option (ι a)) → ℂ, ∀ x, (∀ A ∈ T, eval x A = 0) ↔ ∀ w, eval x (aux_decl_339 fun w' => c (w, w')) = 0) ∧
  ∀ P : ∀ a, MvPolynomial (ι a) ℂ, aux_sym_3715 Γ P → (∀ i, AuxStruct54 Γ i → aux_sym_3715 Γ fun a => pderiv (i a) (P a)) ∧ (AuxStruct23 Γ fun a => {u : Unit → ℂ | ∃ m, (P a).coeff m = u ()}) ∧ aux_sym_4950 Γ fun a => Irreducible (P a)
def complexComputableDef_2 : Prop := ∀ (L : ComplexComputableStruct) (P : ℕ × (ℕ → ℂ) → ℕ → Prop) (b : ℕ → ℕ), Primrec b → (aux_sym_4950 ((top L).aux_sym_9982 fun _ => ℕ) fun z => P z.1 z.2) → (∀ a, Monotone (P a) ∧ ∃ N, P a N) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k a, a.1 ≤ b k → P a (G k)

structure AuxStruct41 : Prop where
  mor : mvpolyComplexDef_18
  aux_sym_8004 : auxDef_1853
  aux_sym_7902 : auxDef_7525
  num : AuxNs1720
  aux_sym_8752 : complexOptionSumDef_4
  bdd : auxDef_691
  aux_sym_5331 : auxDef_4762

end aux_sym_4970.AuxStruct245
