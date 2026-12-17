import Proofs.WittVector.WittSubmoduleZmod
import Proofs.WittVector.WittMatrixDetLe2
import Proofs.WittVector.WittMatrixLinearMap3

section

open Filter
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

namespace AuxNs846

variable {p m : ℕ}

theorem aux_lem_1251 {s : aux_sym_2902 p m} {i a : ℕ} (hs : auxDef_2442 s i) (ha0 : a ≠ 0) (hai : a ≠ i) : s.1 (aux_sym_253 a) =
    aux_sym_253 a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]

variable [Fact p.Prime]

theorem aux_eq_lem_7398 {s : aux_sym_2902 p m} {i a : ℕ} (hs : auxDef_2442 s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    aux_sym_192 s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [aux_eq_lem_875, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (aux_sym_253 _) = aux_sym_253 l
    rw [hs, Equiv.swap_apply_self]

variable {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ}

theorem aux_eq_lem_9609 (X : AuxNs2134 m Ω κ) {s : aux_sym_2902 p m} {i a : ℕ} (hs : auxDef_2442 s i) (ha0 : a ≠ 0)
    (hai : a ≠ i) :
    X.auxDef_9838 s (X.aux_sym_1545 a) = X.aux_sym_1545 a := by
  refine AuxNs5727.ext ?_ ?_
  · change X.act.aux_sym_4638 s (X.aux_sym_1545 a).up = (X.aux_sym_1545 a).up
    rw [X.aux_eq_lem_13061, X.aux_sym_2144 s _ (.inl (Submodule.fg_span_singleton _)), aux_sym_251, aux_eq_lem_332,
        Set.image_singleton,
      aux_lem_1251 hs ha0 hai]
  · change X.act.aux_sym_4638 s (X.aux_sym_1545 a).aux_sym_9054 = (X.aux_sym_1545 a).aux_sym_9054
    rw [X.aux_eq_lem_3632, X.aux_sym_2144 s _ (.inr (SubmoduleFilterNs.aux_lem_3249 a)), aux_eq_lem_7398 hs ha0 hai]

end AuxNs846

open AuxNs846 in
theorem aux_lem_16565 : AuxNs846 := by
  intro h_step_10567 p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • y =
      auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • y := fun D => by
    rw [smul_smul, X.aux_eq_lem_7418, aux_eq_lem_9609 X hs ha0 hai, mul_smul, hy]
  have hT' : eventuallyFilterDef_6 p (fun D => auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((h_step_10567 p Ω _).2.1 _ _ hT hT').symm

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

def AuxNs5275 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ)
    (X : AuxNs2134 m Ω κ) (Λ : WittStruct X) (s : aux_sym_2902 p m) (i : ℕ)
  (v : AuxNs5926 p) (j : ℕ), auxDef_2442 s i → v 0 = 0 → v i = 0 → v.auxDef_149 → j ≤ m + 1 →
  X.Over {N | AuxNs6004 1 i N} (Λ.line v j) ∧
    (Λ.line v j ⊞₂ X.ζ (aux_decl_292 (aux_sym_253 i) (m + 1 - j))) ⊞₂ X.ζ (aux_sym_251 (aux_sym_253 i)) =
      X.a s • Λ.pt ((p : AuxNs265 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (aux_sym_251 (aux_sym_253 i))

def AuxNs3981 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : aux_sym_2902 p m, auxDef_2442 s i

def AuxNs6260 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : aux_sym_2902 p m) (v : AuxNs5926 p) (i : ℕ),
    v 0 = 0 →
  g.1 (aux_sym_253 0) = aux_sym_253 0 → aux_sym_192 g (hyp 1 0) = hyp 1 0 → v.auxDef_149 →
  (sumDef_236 g v) 0 = 0 ∧ (sumDef_236 g v).auxDef_149 ∧
      ((∀ l, v l ≠ 0 → g.1 (aux_sym_253 l) i = 0) → (sumDef_236 g v) i = 0) ∧
    ∀ c : AuxNs265 p, sumDef_236 g (c • v) = c • sumDef_236 g v

def AuxNs4101 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (m : ℕ) (ι : ℕ ↪ ℕ)
    (h : aux_sym_4202) (L : Finset ℕ),
  ∃ i ∉ L, aux_decl_574 h (aux_sym_4243 ι (aux_sym_253 i : aux_sym_7019 p m)) = aux_sym_4243 ι (aux_sym_253 i) ∧ ∀ x : W.M.F,
      aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} x → h • x = x

def AuxNs1029 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) [W.IsDense]
    (D : AuxNs413 W) (S : aux_sym_10109 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ aux_decl_165 p → AuxNs149 p (aux_sym_9676 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} (S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 (aux_sym_253 i : aux_sym_7019 p m) k)) ∧
      aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} (S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 i : aux_sym_7019 p m)))

def primeNnrealDef_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) [W.IsDense]
    (D : AuxNs413 W) (S : aux_sym_10109 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ aux_decl_165 p → AuxNs149 p (aux_sym_9676 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : aux_sym_4202) (a a' : aux_sym_7019 p m) (j : ℕ), auxDef_11798 a → auxDef_11798 a' → j ≤ m + 1 → aux_decl_574 h (aux_sym_4243 ι a) =
      aux_sym_4243 ι a' →
    h • S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 a j) = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 a' j)

def zmodPrimeListDef_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : AuxNs5926 p),
  ∃ u : List (aux_sym_7019 p m × aux_sym_7932 p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 =
      (p : ZMod (p ^ (m + 1))) ^ c • aux_sym_253 k) ∧
    (wittListSumDef u).aux_decl_141 (m + 1) w

def AuxNs4194 : Prop := wittPrimeFinsetDef_3 → zmodPrimeListDef_3

def AuxNs6465 : Prop := AuxNs2258 → primeNnrealDef_8 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p]
    (W : zmodPrimeDef_17 p) [W.IsDense] (D : AuxNs413 W) (S : aux_sym_10109 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ aux_decl_165 p → AuxNs149 p (aux_sym_9676 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ)
  (φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26) (hφ : aux_sym_3844.AuxNs2400 φ),
      (∀ N, AuxNs3625 N → aux_sym_2222 hφ (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) →
  ∀ (h : aux_sym_4202) (g s : aux_sym_2902 p m) (i E : ℕ) (u : List (aux_sym_7019 p m × aux_sym_7932 p)), auxDef_2442 s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ aux_decl_574 h (aux_sym_4243 ι l.1) =
        aux_sym_4243 ι (g.1 l.1)) →
    aux_decl_574 h (aux_sym_4243 ι (aux_sym_253 i : aux_sym_7019 p m)) = aux_sym_4243 ι (aux_sym_253 i) →
            (∀ x : W.M.F, aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} x → h • x = x) →
    h • aux_sym_2222 hφ (X.a s • X.aux_sym_9569 E u) = aux_sym_2222 hφ (X.a s • X.aux_sym_9569 E (u.map fun l => (g.1 l.1, l.2)))

def AuxNs2766 : Prop :=
  AuxNs3848 → zmodPrimeListDef_3 → AuxNs6465 → AuxNs2258 → primeNnrealDef_8 → ∀ (p : ℕ) [Fact p.Prime]
      [NeZero p] (W : zmodPrimeDef_17 p) [W.IsDense] (D : AuxNs413 W) (S : aux_sym_10109 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ aux_decl_165 p → AuxNs149 p (aux_sym_9676 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ)
  (φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26) (hφ : aux_sym_3844.AuxNs2400 φ),
      (∀ N, AuxNs3625 N → aux_sym_2222 hφ (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) →
  ∀ (O : WittListStruct X) (h : aux_sym_4202) (g s : aux_sym_2902 p m) (i : ℕ) (w : AuxNs5926 p), auxDef_2442 s i → i ≠ 0 → w 0 =
      0 → w i = 0 →
    g.1 (aux_sym_253 0) = aux_sym_253 0 → aux_sym_192 g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (aux_sym_253 l) i = 0 ∧ aux_decl_574 h (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) = aux_sym_4243 ι (g.1 (aux_sym_253 l))) →
    aux_decl_574 h (aux_sym_4243 ι (aux_sym_253 i : aux_sym_7019 p m)) = aux_sym_4243 ι (aux_sym_253 i) →
            (∀ x : W.M.F, aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} x → h • x = x) →
    h • aux_sym_2222 hφ (X.a s • O.pt w) = aux_sym_2222 hφ (X.a s • O.pt (sumDef_236 g w))

def AuxNs1272 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) [W.IsDense]
    (D : AuxNs413 W) (S : aux_sym_10109 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ aux_decl_165 p → AuxNs149 p (aux_sym_9676 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ)
  (φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26) (hφ : aux_sym_3844.AuxNs2400 φ),
      (∀ N, AuxNs3625 N → aux_sym_2222 hφ (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : AuxNs5727 W.M), X.Over {N | AuxNs6004 1 i N} y →
      aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} n.up →
    aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} n.aux_sym_9054 → n.AuxNs5301 (aux_sym_2222 hφ y)

def primeDef_173 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (h : aux_sym_4202),
  (∀ x y : W.M.F, h • (x ⊞₂ y) = h • x ⊞₂ h • y) ∧
    ∀ (n : AuxNs5727 W.M) (x : W.M.F), h • n.up = n.up → h • n.aux_sym_9054 = n.aux_sym_9054 → n.AuxNs5301 x → n.AuxNs5301 (h • x)

def AuxNs5755 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) [W.IsDense]
    (D : AuxNs413 W) (S : aux_sym_10109 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ aux_decl_165 p → AuxNs149 p (aux_sym_9676 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : AuxNs5727 W.M, aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} n.up → aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} n.aux_sym_9054 →
      n.AuxNs5301 x ∧ n.AuxNs5301 y) →
    (x ⊞₂ S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 (aux_sym_253 i : aux_sym_7019 p m) k)) ⊞₂ S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 i : aux_sym_7019 p m)) =
      (y ⊞₂ S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 (aux_sym_253 i : aux_sym_7019 p m) k)) ⊞₂ S.aux_sym_10683 (aux_sym_9676 U) lam ι
          (aux_sym_251 (aux_sym_253 i : aux_sym_7019 p m)) → x = y

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

private theorem eq_zero_of_prime_lem_21 {p : ℕ} [Fact p.Prime] {v : AuxNs5926 p} {l : ℕ} (c : AuxNs265 p)
    (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem ne_zero_of_prime_lem_9 {p : ℕ} [Fact p.Prime] {v : AuxNs5926 p} {l : ℕ} {c : AuxNs265 p}
    (h : (c • v) l ≠ 0) :
    v l ≠ 0 := fun e => h (eq_zero_of_prime_lem_21 c e)

theorem aux_lem_20357 (aux_sym_3399 : AuxNs5275) (h_step_22393 : AuxNs3981) (h_step_6839 : AuxNs6260) (fname : AuxNs4101)
    (h_step_21065 : AuxNs1029) (h_step_41012 : primeNnrealDef_8) (aux_sym_4681 : zmodPrimeListDef_3) (h_step_30211 : AuxNs6465)
    (h_step_40720 : AuxNs2766)
    (hz : AuxNs2258) (h_step_3781 : AuxNs1272) (h_step_53652 : primeDef_173) (h_step_44296 : AuxNs5755) :
        auxDef_7597 := by
  intro lim p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ Λ h g v j link h0 hu hj hg0 hgh h_step_27897
  obtain ⟨i, h_step_52682, h_step_18435, hfix⟩ := fname p W m ι h
    (insert 0 (v.support ∪ v.support.biUnion fun l => (g.1 (aux_sym_253 l)).support))
  have aux_sym_8999 : i ≠ 0 := fun e => h_step_52682 (e ▸ Finset.mem_insert_self _ _)
  have h_step_41242 : v i = 0 := by
    by_contra aux_sym_8036
    exact h_step_52682 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 aux_sym_8036)))
  have hgi : ∀ l, v l ≠ 0 → g.1 (aux_sym_253 l) i = 0 := fun l hl => by
    by_contra aux_sym_8036
    exact h_step_52682 (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finsupp.mem_support_iff.2 hl, Finsupp.mem_support_iff.2 aux_sym_8036⟩)))
  obtain ⟨s, hs⟩ := h_step_22393 p m i
  obtain ⟨h_step_51736, hu', hi', aux_sym_2955⟩ := h_step_6839 p m g v i h0 hg0 hgh hu
  obtain ⟨aux_sym_7136, e1⟩ := aux_sym_3399 p m Ω κ X Λ s i v j hs h0 h_step_41242 hu hj
  obtain ⟨h_step_20901, e2⟩ := aux_sym_3399 p m Ω κ X Λ s i (sumDef_236 g v) j hs h_step_51736 (hi' hgi) hu' hj
  have aux_sym_1032 := h_step_40720 lim aux_sym_4681 h_step_30211 hz h_step_41012 p W D S U lam m hU hI ok ι Ω κ X φ hφ link
      Λ.toWittListStruct h g s i
    ((p : AuxNs265 p) ^ (m + 1 - j) • v) hs aux_sym_8999 (eq_zero_of_prime_lem_21 _ h0) (eq_zero_of_prime_lem_21 _ h_step_41242) hg0 hgh
    (fun l hl => ⟨hgi l (ne_zero_of_prime_lem_9 hl), h_step_27897 l (ne_zero_of_prime_lem_9 hl)⟩) h_step_18435 hfix
  rw [aux_sym_2955] at aux_sym_1032
  have h_step_20839 : AuxNs3625 (aux_decl_292 (aux_sym_253 i : aux_sym_7019 p m) (m + 1 - j)) := .inl (aux_lem_21026 _ _)
  have h_step_50240 : AuxNs3625 (aux_sym_251 (aux_sym_253 i : aux_sym_7019 p m)) := .inl (Submodule.fg_span_singleton _)
  have on := h_step_21065 p W D S U lam m hU hI ok ι i (m + 1 - j) (Nat.sub_le _ _)
  replace e1 := congrArg (aux_sym_2222 hφ) e1
  replace e2 := congrArg (aux_sym_2222 hφ) e2
  simp only [aux_sym_2222, aux_sym_3844.aux_sym_1736] at e1 e2
  rw [← aux_sym_2222, ← aux_sym_2222, ← aux_sym_2222, ← aux_sym_2222, link _ h_step_20839, link _ h_step_50240] at e1 e2
  replace e1 := congrArg (h • ·) e1
  simp only [(h_step_53652 p W h).1, hfix _ on.1, hfix _ on.2] at e1
  rw [aux_sym_1032] at e1
  refine h_step_44296 p W D S U lam m hU hI ok ι i (m + 1 - j) _ _ (Nat.sub_le _ _)
      (fun n aux_sym_10764 hdn => ⟨?_, ?_⟩)
    (e1.trans e2.symm)
  · exact (h_step_53652 p W h).2 n _ (hfix _ aux_sym_10764) (hfix _ hdn)
      (h_step_3781 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n aux_sym_7136 aux_sym_10764 hdn)
  · exact h_step_3781 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n h_step_20901 aux_sym_10764 hdn

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

namespace AuxNs5275

variable {p : ℕ} {m : ℕ} {s : aux_sym_2902 p m} {i : ℕ}

theorem aux_lem_28597 (hs : auxDef_2442 s i) (l : ℕ) : aux_sym_1256.aux_sym_53 s l =
    aux_sym_1256.aux_sym_53 1 (Equiv.swap 0 i l) := by
  simp only [aux_sym_1256.aux_sym_53, hs l]
  rfl

theorem aux_eq_lem_2447 (hs : auxDef_2442 s i) : s.1 (aux_sym_253 0) = aux_sym_253 i := by
  rw [hs 0, Equiv.swap_apply_left]

theorem aux_eq_lem_16416 (hs : auxDef_2442 s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (aux_lem_28597 hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [aux_lem_28597 hs, Equiv.swap_apply_self]

theorem of_prime_lem_123 [Fact p.Prime] (hs : auxDef_2442 s i) {N : aux_sym_10453 p m} (h : AuxNs6004 1 0 N) :
    AuxNs6004 1 i (aux_sym_192 s N) := by
  have aux_sym_864 := h.aux_sym_192 s
  rw [mul_one] at aux_sym_864
  unfold AuxNs6004 at aux_sym_864 ⊢
  rw [aux_eq_lem_16416 hs, aux_lem_28597 hs, Equiv.swap_apply_left] at aux_sym_864
  exact aux_sym_864

variable [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {X : AuxNs2134 m Ω κ}

theorem aux_eq_lem_3574 (g : aux_sym_2902 p m) {M : aux_sym_3844.{0} (aux_sym_7932 p)} {Φ : Ω.toAuxStruct26.Hom M.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ)
    (x : Ω.F) :
    aux_sym_2222 h (X.a g • x) = aux_sym_2222 ((X.act.aux_lem_29522 g).comp h) x :=
  aux_sym_6440.ext (funext fun _ => rfl)

theorem aux_lem_6430 (hs : auxDef_2442 s i) {y : Ω.F} (hy : X.Over {N | AuxNs6004 1 0 N} y) :
    X.Over {N | AuxNs6004 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [aux_eq_lem_3574]
  refine hy M _ _ n fun N hN => ?_
  rw [← aux_eq_lem_3574, X.aux_eq_lem_3935 s (AuxNs6004.aux_sym_2611 hN)]
  exact hn _ (of_prime_lem_123 hs hN)

end AuxNs5275

open AuxNs5275 in
theorem aux_lem_12129 : AuxNs5275 := by
  intro p _ m Ω κ X Λ s i v j hs aux_sym_10642 h_step_41242 aux_sym_6589 hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j aux_sym_10642 h_step_41242 aux_sym_6589 hj hs
  refine ⟨fix ▸ aux_lem_6430 hs (Λ.aux_sym_1635 v j aux_sym_10642 aux_sym_6589 hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.aux_sym_4634 v j aux_sym_10642 aux_sym_6589 hj)
  simp only [AuxNs723.aux_sym_7451] at law
  rwa [fix, X.aux_eq_lem_3935 s (.inl (aux_lem_21026 (aux_sym_253 0) (m + 1 - j))),
    X.aux_eq_lem_3935 s (.inl (Submodule.fg_span_singleton (aux_sym_253 0 : aux_sym_7019 p m))), aux_eq_lem_5195, aux_eq_lem_332,
        Set.image_singleton,
    aux_eq_lem_2447 hs] at law

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

end

section

open Filter
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.aux_sym_1256

namespace AuxNs3981

def linearMapZmodFinsuppDef_2 (p m i : ℕ) : aux_sym_7019 p m ≃ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)

theorem aux_eq_lem_9441 (p m i l : ℕ) : linearMapZmodFinsuppDef_2 p m i (aux_sym_253 l) = aux_sym_253 (Equiv.swap 0 i l) := by
  simp [linearMapZmodFinsuppDef_2, aux_sym_253]

theorem aux_mem_lem_720 (p m i : ℕ) : linearMapZmodFinsuppDef_2 p m i ∈ aux_sym_2902 p m := by
  show ∀ᶠ n in atTop, linearMapZmodFinsuppDef_2 p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := aux_eq_lem_9441 p m i n
  simpa [aux_sym_253, Equiv.swap_apply_of_ne_of_ne h0 hi] using this

end AuxNs3981

open AuxNs3981 in
theorem aux_lem_8153 : AuxNs3981 := fun p _ m i =>
  ⟨⟨linearMapZmodFinsuppDef_2 p m i, aux_mem_lem_720 p m i⟩, fun l => aux_eq_lem_9441 p m i l⟩

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_4249.aux_sym_1256

namespace AuxNs4101

theorem aux_lem_3416 (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset aux_sym_247) :
    ∃ i ∉ L, aux_sym_6593 p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => aux_sym_6593 p m ι l) ⁻¹' (I : Set aux_sym_247)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e =>
        ι.injective (AuxNs1767.aux_lem_32138.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem eq_of_finset_lem_227 {Γ : Type} {h : auxDef_4947} {I J : Finset aux_sym_247} (hI : Renaming h.1 I)
    (hd : Disjoint J I)
    {Z : aux_sym_1797 → Γ} (aux_sym_5944 : DependsOn Z (J : Set aux_sym_247)) : aux_decl_574 h Z = Z := by
  have symm := (AuxNs811.iff_of_finset_lem_51.1 (AuxNs1985.aux_lem_32080 hI)).1
  refine funext fun ω => aux_sym_5944 fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn

end AuxNs4101

open AuxNs4101 in
theorem aux_lem_8157 : AuxNs4101 := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, h_step_52682, h_step_50391⟩ := aux_lem_3416 p m ι L I
  have hd : Disjoint {aux_sym_6593 p m ι i} I := Finset.disjoint_singleton_left.2 h_step_50391
  refine ⟨i, h_step_52682, eq_of_finset_lem_227 hI hd (of_finset_lem_47 (Finset.mem_singleton_self _)),
      fun x hx => ?_⟩
  exact hx h I hI hd

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

private theorem eq_of_prime_nnreal_lem_3 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}
    (S : aux_sym_10109 D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : AuxNs149 p (aux_sym_9676 U) lam) (ι : ℕ ↪ ℕ) (h : aux_sym_4202) {a : aux_sym_7019 p m}
    (ha : auxDef_11798 a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 a j) = S.G (aux_sym_9676 U) (m + 1) j (aux_decl_574 h (aux_sym_4243 ι a)) := by
  rw [S.aux_eq_lem_9022 (aux_lem_21026 a j), S.aux_eq_lem_15536 ok.pf ha hj, (S.aux_sym_10068 ok.pf hj).eqv h _ (aux_lem_10788 ha)]

theorem aux_lem_26962 : primeNnrealDef_8 := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj aux_sym_6589
  rw [eq_of_prime_nnreal_lem_3 S ok ι h ha hj, aux_sym_6589]
  exact ((one_smul _ _).symm.trans (eq_of_prime_nnreal_lem_3 S ok ι 1 ha' hj)).symm

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

end
