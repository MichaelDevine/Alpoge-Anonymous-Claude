module

public import Proofs.WittVector.WittPrimeFinset4
public import Proofs.Matrix.MatrixZmodPrime39
public import Proofs.Topology.PrimeFilterNnreal6
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureMatrixTendsto17

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

def AuxNs5275 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ) (Λ : WittStruct X) (s : aux_sym_2902 p m) (i : ℕ)
  (v : AuxNs5926 p) (j : ℕ), auxDef_2442 s i → v 0 = 0 → v i = 0 → v.auxDef_149 → j ≤ m + 1 →
  X.Over {N | AuxNs6004 1 i N} (Λ.line v j) ∧
    (Λ.line v j ⊞₂ X.ζ (aux_decl_292 (aux_sym_253 i) (m + 1 - j))) ⊞₂ X.ζ (aux_sym_251 (aux_sym_253 i)) =
      X.a s • Λ.pt ((p : AuxNs265 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (aux_sym_251 (aux_sym_253 i))

def AuxNs3981 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : aux_sym_2902 p m, auxDef_2442 s i

def AuxNs6260 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : aux_sym_2902 p m) (v : AuxNs5926 p) (i : ℕ), v 0 = 0 →
  g.1 (aux_sym_253 0) = aux_sym_253 0 → aux_sym_192 g (hyp 1 0) = hyp 1 0 → v.auxDef_149 →
  (sumDef_236 g v) 0 = 0 ∧ (sumDef_236 g v).auxDef_149 ∧ ((∀ l, v l ≠ 0 → g.1 (aux_sym_253 l) i = 0) → (sumDef_236 g v) i = 0) ∧
    ∀ c : AuxNs265 p, sumDef_236 g (c • v) = c • sumDef_236 g v

def AuxNs4101 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (m : ℕ) (ι : ℕ ↪ ℕ) (h : aux_sym_4202) (L : Finset ℕ),
  ∃ i ∉ L, aux_decl_574 h (aux_sym_4243 ι (aux_sym_253 i : aux_sym_7019 p m)) = aux_sym_4243 ι (aux_sym_253 i) ∧ ∀ x : W.M.F, aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} x → h • x = x

def AuxNs1029 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) [W.IsDense] (D : AuxNs413 W) (S : aux_sym_10109 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ aux_decl_165 p → AuxNs149 p (aux_sym_9676 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} (S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 (aux_sym_253 i : aux_sym_7019 p m) k)) ∧
      aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} (S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 i : aux_sym_7019 p m)))

def primeNnrealDef_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) [W.IsDense] (D : AuxNs413 W) (S : aux_sym_10109 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ aux_decl_165 p → AuxNs149 p (aux_sym_9676 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : aux_sym_4202) (a a' : aux_sym_7019 p m) (j : ℕ), auxDef_11798 a → auxDef_11798 a' → j ≤ m + 1 → aux_decl_574 h (aux_sym_4243 ι a) = aux_sym_4243 ι a' →
    h • S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 a j) = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 a' j)

def zmodPrimeListDef_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : AuxNs5926 p),
  ∃ u : List (aux_sym_7019 p m × aux_sym_7932 p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 = (p : ZMod (p ^ (m + 1))) ^ c • aux_sym_253 k) ∧
    (wittListSumDef u).aux_decl_141 (m + 1) w

def AuxNs4194 : Prop := wittPrimeFinsetDef_3 → zmodPrimeListDef_3

def AuxNs6465 : Prop := AuxNs2258 → primeNnrealDef_8 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) [W.IsDense] (D : AuxNs413 W) (S : aux_sym_10109 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ aux_decl_165 p → AuxNs149 p (aux_sym_9676 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ)
  (φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26) (hφ : aux_sym_3844.AuxNs2400 φ), (∀ N, AuxNs3625 N → aux_sym_2222 hφ (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) →
  ∀ (h : aux_sym_4202) (g s : aux_sym_2902 p m) (i E : ℕ) (u : List (aux_sym_7019 p m × aux_sym_7932 p)), auxDef_2442 s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ aux_decl_574 h (aux_sym_4243 ι l.1) = aux_sym_4243 ι (g.1 l.1)) →
    aux_decl_574 h (aux_sym_4243 ι (aux_sym_253 i : aux_sym_7019 p m)) = aux_sym_4243 ι (aux_sym_253 i) → (∀ x : W.M.F, aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} x → h • x = x) →
    h • aux_sym_2222 hφ (X.a s • X.aux_sym_9569 E u) = aux_sym_2222 hφ (X.a s • X.aux_sym_9569 E (u.map fun l => (g.1 l.1, l.2)))

def AuxNs2766 : Prop := AuxNs3848 → zmodPrimeListDef_3 → AuxNs6465 → AuxNs2258 → primeNnrealDef_8 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) [W.IsDense] (D : AuxNs413 W) (S : aux_sym_10109 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ aux_decl_165 p → AuxNs149 p (aux_sym_9676 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ)
  (φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26) (hφ : aux_sym_3844.AuxNs2400 φ), (∀ N, AuxNs3625 N → aux_sym_2222 hφ (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) →
  ∀ (O : WittListStruct X) (h : aux_sym_4202) (g s : aux_sym_2902 p m) (i : ℕ) (w : AuxNs5926 p), auxDef_2442 s i → i ≠ 0 → w 0 = 0 → w i = 0 →
    g.1 (aux_sym_253 0) = aux_sym_253 0 → aux_sym_192 g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (aux_sym_253 l) i = 0 ∧ aux_decl_574 h (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) = aux_sym_4243 ι (g.1 (aux_sym_253 l))) →
    aux_decl_574 h (aux_sym_4243 ι (aux_sym_253 i : aux_sym_7019 p m)) = aux_sym_4243 ι (aux_sym_253 i) → (∀ x : W.M.F, aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} x → h • x = x) →
    h • aux_sym_2222 hφ (X.a s • O.pt w) = aux_sym_2222 hφ (X.a s • O.pt (sumDef_236 g w))

def AuxNs1272 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) [W.IsDense] (D : AuxNs413 W) (S : aux_sym_10109 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ aux_decl_165 p → AuxNs149 p (aux_sym_9676 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ)
  (φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26) (hφ : aux_sym_3844.AuxNs2400 φ), (∀ N, AuxNs3625 N → aux_sym_2222 hφ (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : AuxNs5727 W.M), X.Over {N | AuxNs6004 1 i N} y → aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} n.up →
    aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} n.aux_sym_9054 → n.AuxNs5301 (aux_sym_2222 hφ y)

def primeDef_173 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (h : aux_sym_4202),
  (∀ x y : W.M.F, h • (x ⊞₂ y) = h • x ⊞₂ h • y) ∧
    ∀ (n : AuxNs5727 W.M) (x : W.M.F), h • n.up = n.up → h • n.aux_sym_9054 = n.aux_sym_9054 → n.AuxNs5301 x → n.AuxNs5301 (h • x)

def AuxNs5755 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) [W.IsDense] (D : AuxNs413 W) (S : aux_sym_10109 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ aux_decl_165 p → AuxNs149 p (aux_sym_9676 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : AuxNs5727 W.M, aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} n.up → aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} n.aux_sym_9054 →
      n.AuxNs5301 x ∧ n.AuxNs5301 y) →
    (x ⊞₂ S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 (aux_sym_253 i : aux_sym_7019 p m) k)) ⊞₂ S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 i : aux_sym_7019 p m)) =
      (y ⊞₂ S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 (aux_sym_253 i : aux_sym_7019 p m) k)) ⊞₂ S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 i : aux_sym_7019 p m)) → x = y

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
