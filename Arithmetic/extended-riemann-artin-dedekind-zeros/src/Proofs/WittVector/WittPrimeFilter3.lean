module

public import Proofs.Topology.PrimeFilterNnreal6
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

def auxDef_6100 : Prop := ∀ (L : Type) [aux_sym_7861 L] (x y : aux_sym_6440 L), aux_sym_7087 x y 0 → x = y

def AuxNs5817 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | AuxNs6004 1 0 N} x → X.Over {N | AuxNs6004 1 0 N} y →
  aux_sym_7087 ((x ⊞₂ X.ζ (aux_decl_292 (aux_sym_253 0) k)) ⊞₂ X.ζ (aux_sym_251 (aux_sym_253 0))) ((y ⊞₂ X.ζ (aux_decl_292 (aux_sym_253 0) k)) ⊞₂ X.ζ (aux_sym_251 (aux_sym_253 0))) c → aux_sym_7087 x y c

def primeDef_105 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ) (𝒩 : Set (aux_sym_10453 p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → eventuallyFilterDef_6 p x y → X.Over 𝒩 y

def primeListDef_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : AuxNs5926 p), w 0 = 0 →
  ∃ u : List (aux_sym_7019 p m × aux_sym_7932 p), (∀ l ∈ u, l.1 0 = 0) ∧ (wittListSumDef u).aux_decl_141 (m + 1) w

def AuxNs3027 : Prop := AuxNs3848 → primeListDef_2 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ) (O : WittListStruct X) (w w' : AuxNs5926 p),
  w 0 = 0 → w' 0 = 0 → w.aux_decl_141 (m + 1) w' → O.pt w = O.pt w'

def AuxNs4557 : Prop := AuxNs3848 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ) (O : WittListStruct X) (a : aux_sym_7019 p m) (j : ℕ),
  a 0 = 0 → auxDef_11798 a → j ≤ m + 1 → auxDef_9934 O (auxDef_546 a) j (X.ζ (aux_decl_292 a j))

def AuxNs1429 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ) (O : WittListStruct X) (g : aux_sym_2902 p m) (v : AuxNs5926 p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (aux_sym_253 0) = aux_sym_253 0 → aux_sym_192 g (hyp 1 0) = hyp 1 0 → auxDef_9934 O v j y → auxDef_9934 O (sumDef_236 g v) j (X.a g • y)

def wittPrimeDef_6 : Prop := AuxNs3848 → AuxNs5817 → primeDef_105 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ) (O : WittListStruct X) (a : ℕ) (t : (aux_sym_7932 p)ˣ)
  (v : AuxNs5926 p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → auxDef_9934 O v j y →
  ∃ y', auxDef_9934 O (v.update a (WittVector.teichmuller p (t : aux_sym_7932 p) * v a)) j y' ∧
    eventuallyFilterDef_6 p (fun D => auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • y) y'

def AuxNs5778 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ) (g : aux_sym_2902 p m) (i : ℕ) (a : aux_sym_7019 p m) (j : ℕ),
  a 0 = 0 → a i = 0 → auxDef_2442 g i → X.a g • X.ζ (aux_decl_292 a j) = X.ζ (aux_decl_292 a j)

def primeDef_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : aux_sym_2902 p m) (i : ℕ), auxDef_2442 s i → g.1 (aux_sym_253 0) = aux_sym_253 0 →
  g.1 (aux_sym_253 i) = aux_sym_253 i → aux_sym_192 g (hyp 1 0) = hyp 1 0 → aux_sym_192 g (hyp 1 i) = hyp 1 i → s * g = g * s

def AuxNs846 : Prop := AuxNs3848 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ) (s : aux_sym_2902 p m) (i a : ℕ) (t : (aux_sym_7932 p)ˣ) (y y' : Ω.F),
  auxDef_2442 s i → a ≠ 0 → a ≠ i → X.a s • y = y →
  eventuallyFilterDef_6 p (fun D => auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • y) y' → X.a s • y' = y'

def AuxNs6405 : Prop := AuxNs6008 → AuxNs3316 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (AuxNs5926 p)),
  (∀ a : aux_sym_7019 p m, auxDef_11798 a → (∀ f ∈ F, a f = 0) → auxDef_546 a ∈ C) →
  (∀ v v' : AuxNs5926 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.aux_decl_141 (m + 1) v' → v' ∈ C) →
  (∀ (g : aux_sym_2902 p m) (v : AuxNs5926 p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (aux_sym_253 f) = aux_sym_253 f ∧ aux_sym_192 g (hyp 1 f) = hyp 1 f) → sumDef_236 g v ∈ C) →
  (∀ (a : ℕ) (t : (aux_sym_7932 p)ˣ) (v : AuxNs5926 p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
    v.update a (WittVector.teichmuller p (t : aux_sym_7932 p) * v a) ∈ C) →
  ∀ v : AuxNs5926 p, v.auxDef_149 → (∀ f ∈ F, v f = 0) → v ∈ C

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
