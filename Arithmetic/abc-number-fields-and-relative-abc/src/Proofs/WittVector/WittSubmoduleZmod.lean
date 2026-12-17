import Proofs.WittVector.WittMatrixDet18
import Proofs.WittVector.WittMatrixDetLe2

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {X : AuxNs2134 m Ω κ}

def auxDef_9934 (O : WittListStruct X) (v : AuxNs5926 p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | AuxNs6004 1 0 N} y ∧
    (y ⊞₂ X.ζ (aux_decl_292 (aux_sym_253 0) (m + 1 - j))) ⊞₂ X.ζ (aux_sym_251 (aux_sym_253 0)) =
        O.pt ((p : AuxNs265 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (aux_sym_251 (aux_sym_253 0))

def auxDef_2442 (g : aux_sym_2902 p m) (i : ℕ) : Prop := ∀ l, g.1 (aux_sym_253 l) = aux_sym_253 (Equiv.swap 0 i l)

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

def auxDef_6100 : Prop := ∀ (L : Type) [aux_sym_7861 L] (x y : aux_sym_6440 L), aux_sym_7087 x y 0 → x = y

def AuxNs5817 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ)
    (X : AuxNs2134 m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | AuxNs6004 1 0 N} x → X.Over {N | AuxNs6004 1 0 N} y →
  aux_sym_7087 ((x ⊞₂ X.ζ (aux_decl_292 (aux_sym_253 0) k)) ⊞₂ X.ζ (aux_sym_251 (aux_sym_253 0)))
      ((y ⊞₂ X.ζ (aux_decl_292 (aux_sym_253 0) k)) ⊞₂ X.ζ (aux_sym_251 (aux_sym_253 0))) c → aux_sym_7087 x y c

def primeDef_105 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ)
    (X : AuxNs2134 m Ω κ) (𝒩 : Set (aux_sym_10453 p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → eventuallyFilterDef_6 p x y → X.Over 𝒩 y

def primeListDef_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : AuxNs5926 p), w 0 = 0 →
  ∃ u : List (aux_sym_7019 p m × aux_sym_7932 p), (∀ l ∈ u, l.1 0 = 0) ∧ (wittListSumDef u).aux_decl_141 (m + 1) w

def AuxNs3027 : Prop := AuxNs3848 → primeListDef_2 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ)
    (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ) (O : WittListStruct X) (w w' : AuxNs5926 p),
  w 0 = 0 → w' 0 = 0 → w.aux_decl_141 (m + 1) w' → O.pt w = O.pt w'

def AuxNs4557 : Prop := AuxNs3848 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ)
    (X : AuxNs2134 m Ω κ) (O : WittListStruct X) (a : aux_sym_7019 p m) (j : ℕ),
  a 0 = 0 → auxDef_11798 a → j ≤ m + 1 → auxDef_9934 O (auxDef_546 a) j (X.ζ (aux_decl_292 a j))

def AuxNs1429 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ)
    (X : AuxNs2134 m Ω κ) (O : WittListStruct X) (g : aux_sym_2902 p m) (v : AuxNs5926 p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (aux_sym_253 0) = aux_sym_253 0 → aux_sym_192 g (hyp 1 0) = hyp 1 0 → auxDef_9934 O v j y →
      auxDef_9934 O (sumDef_236 g v) j (X.a g • y)

def wittPrimeDef_6 : Prop := AuxNs3848 → AuxNs5817 → primeDef_105 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ)
    (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ) (O : WittListStruct X) (a : ℕ) (t : (aux_sym_7932 p)ˣ)
  (v : AuxNs5926 p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → auxDef_9934 O v j y →
  ∃ y', auxDef_9934 O (v.update a (WittVector.teichmuller p (t : aux_sym_7932 p) * v a)) j y' ∧
    eventuallyFilterDef_6 p (fun D => auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • y) y'

def AuxNs5778 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ)
    (X : AuxNs2134 m Ω κ) (g : aux_sym_2902 p m) (i : ℕ) (a : aux_sym_7019 p m) (j : ℕ),
  a 0 = 0 → a i = 0 → auxDef_2442 g i → X.a g • X.ζ (aux_decl_292 a j) = X.ζ (aux_decl_292 a j)

def primeDef_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : aux_sym_2902 p m) (i : ℕ), auxDef_2442 s i →
    g.1 (aux_sym_253 0) = aux_sym_253 0 →
  g.1 (aux_sym_253 i) = aux_sym_253 i → aux_sym_192 g (hyp 1 0) = hyp 1 0 → aux_sym_192 g (hyp 1 i) = hyp 1 i → s * g = g * s

def AuxNs846 : Prop := AuxNs3848 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ)
    (X : AuxNs2134 m Ω κ) (s : aux_sym_2902 p m) (i a : ℕ) (t : (aux_sym_7932 p)ˣ) (y y' : Ω.F),
  auxDef_2442 s i → a ≠ 0 → a ≠ i → X.a s • y = y →
  eventuallyFilterDef_6 p (fun D => auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • y) y' → X.a s • y' = y'

def AuxNs6405 : Prop := AuxNs6008 → AuxNs3316 →
    ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (AuxNs5926 p)),
  (∀ a : aux_sym_7019 p m, auxDef_11798 a → (∀ f ∈ F, a f = 0) → auxDef_546 a ∈ C) →
  (∀ v v' : AuxNs5926 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.aux_decl_141 (m + 1) v' →
      v' ∈ C) →
  (∀ (g : aux_sym_2902 p m) (v : AuxNs5926 p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (aux_sym_253 f) = aux_sym_253 f ∧ aux_sym_192 g (hyp 1 f) = hyp 1 f) → sumDef_236 g v ∈ C) →
  (∀ (a : ℕ) (t : (aux_sym_7932 p)ˣ) (v : AuxNs5926 p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
    v.update a (WittVector.teichmuller p (t : aux_sym_7932 p) * v a) ∈ C) →
  ∀ v : AuxNs5926 p, v.auxDef_149 → (∀ f ∈ F, v f = 0) → v ∈ C

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

def AuxNs4152 : Prop := wittPrimeFinsetDef_3 → primeListDef_2

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem aux_eq_zero_lem_512 {v : AuxNs5926 p} {l : ℕ} (c : AuxNs265 p) (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem aux_lem_10057 {v v' : AuxNs5926 p} {n : ℕ} (c : AuxNs265 p) (h : v.aux_decl_141 n v') :
    (c • v).aux_decl_141 n (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (h l) c

private theorem aux_eq_zero_lem_523 (v : AuxNs5926 p) : v (v.support.sup id + 1) = 0 := by
  by_contra h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))

theorem aux_lem_13882 (digits : wittPrimeFinsetDef_3) (zero : auxDef_6100) (cancel : AuxNs5817)
    (h_step_23952 : primeDef_105)
    (aux_sym_4681 : AuxNs4152) (aux_sym_8578 : AuxNs3027) (base : AuxNs4557) (move : AuxNs1429) (aux_sym_2624 : wittPrimeDef_6)
    (aux_sym_7131 : AuxNs5778) (h_step_23137 : primeDef_5) (aux_sym_2379 : AuxNs846) (aux_sym_427 : AuxNs6405) :
        auxDef_1103 := by
  intro lim aux_sym_8790 aux_sym_3081 p _ m Ω κ X _ ⟨O⟩
  have uniq : ∀ v j y y', auxDef_9934 O v j y → auxDef_9934 O v j y' → y = y' := fun v j y y' hy hy' =>
    zero _ y y' (cancel p m Ω κ X y y' (m + 1 - j) 0 (Nat.sub_le _ _) hy.1 hy'.1
      (by rw [hy.2, hy'.2]; exact aux_sym_7087.aux_sym_169 _ le_rfl))
  let line : AuxNs5926 p → ℕ → Ω.F := fun v j => @Classical.epsilon Ω.F ⟨0⟩ (auxDef_9934 O v j)
  have aux_sym_5264 : ∀ {v j y}, auxDef_9934 O v j y → line v j = y := fun {v j y} hy =>
    uniq v j _ y (@Classical.epsilon_spec Ω.F (auxDef_9934 O v j) ⟨y, hy⟩) hy
  have h_step_2819 : ∀ v v' j, v 0 = 0 → v' 0 = 0 → v.aux_decl_141 (m + 1) v' →
      O.pt ((p : AuxNs265 p) ^ (m + 1 - j) • v) = O.pt ((p : AuxNs265 p) ^ (m + 1 - j) • v') :=
          fun v v' j h0 h_step_51736 hc =>
    aux_sym_8578 lim (aux_sym_4681 digits) p m Ω κ X O _ _ (aux_eq_zero_lem_512 _ h0) (aux_eq_zero_lem_512 _ h_step_51736)
            (aux_lem_10057 _ hc)
  let C : ℕ → Set (AuxNs5926 p) := fun i =>
      {v | v 0 = 0 → v i = 0 → ∀ j ≤ m + 1, ∃ y, auxDef_9934 O v j y ∧
    ∀ s : aux_sym_2902 p m, auxDef_2442 s i → X.a s • y = y}
  have h_step_23694 : ∀ i (v : AuxNs5926 p), v.auxDef_149 → v 0 = 0 → v i = 0 → v ∈ C i := by
    intro i v hu h0 hi
    have aux_sym_849 : (0 : ℕ) ∈ ({0, i} : Finset ℕ) := by simp
    have aux_sym_929 : i ∈ ({0, i} : Finset ℕ) := by simp
    refine aux_sym_427 aux_sym_8790 aux_sym_3081 p m {0, i} (C i) ?_ ?_ ?_ ?_ v hu ?_
    · intro a ha hF _ _ j hj
      exact ⟨X.ζ (aux_decl_292 a j), base lim p m Ω κ X O a j (hF 0 aux_sym_849) ha hj,
        fun s hs => aux_sym_7131 p m Ω κ X s i a j (hF 0 aux_sym_849) (hF i aux_sym_929) hs⟩
    · intro v v' aux_sym_6589 h_step_28090 h_step_4482 hc _ _ j hj
      obtain ⟨y, hy, hs⟩ := aux_sym_6589 (h_step_28090 0 aux_sym_849) (h_step_28090 i aux_sym_929) j hj
      exact ⟨y, ⟨hy.1, by rw [hy.2, h_step_2819 v v' j (h_step_28090 0 aux_sym_849) (h_step_4482 0 aux_sym_849) hc]⟩, hs⟩
    · intro g v aux_sym_6589 h_step_28090 hg _ _ j hj
      obtain ⟨y, hy, hs⟩ := aux_sym_6589 (h_step_28090 0 aux_sym_849) (h_step_28090 i aux_sym_929) j hj
      refine ⟨X.a g • y, move p m Ω κ X O g v j y (h_step_28090 0 aux_sym_849) (hg 0 aux_sym_849).1 (hg 0 aux_sym_849).2 hy,
          fun s hs' => ?_⟩
      rw [← mul_smul, ← map_mul, h_step_23137 p m g s i hs' (hg 0 aux_sym_849).1 (hg i aux_sym_929).1 (hg 0 aux_sym_849).2 (hg i aux_sym_929).2,
          map_mul,
        mul_smul, hs s hs']
    · intro a t v aux_sym_6589 h_step_28090 ha _ _ j hj
      obtain ⟨y, hy, hs⟩ := aux_sym_6589 (h_step_28090 0 aux_sym_849) (h_step_28090 i aux_sym_929) j hj
      have ha0 : a ≠ 0 := fun e => ha (e ▸ aux_sym_849)
      have hai : a ≠ i := fun e => ha (e ▸ aux_sym_929)
      obtain ⟨y', hy', ht⟩ := aux_sym_2624 lim cancel h_step_23952 p m Ω κ X O a t v j y ha0 (h_step_28090 0 aux_sym_849) hj hy
      exact ⟨y', hy', fun s hs' => aux_sym_2379 lim p m Ω κ X s i a t y y' hs' ha0 hai (hs s hs') ht⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact h0
      · rw [Finset.mem_singleton.1 hf]; exact hi
  have good : ∀ v j, v 0 = 0 → v.auxDef_149 → j ≤ m + 1 → auxDef_9934 O v j (line v j) := by
    intro v j h0 hu hj
    obtain ⟨y, hy, -⟩ := h_step_23694 _ v hu h0 (aux_eq_zero_lem_523 v) h0 (aux_eq_zero_lem_523 v) j hj
    rw [aux_sym_5264 hy]
    exact hy
  refine ⟨{
    toWittListStruct := O
    line := line
    congr := ?_
    int := ?_
    fld_2058 := ?_
    fld_733 := ?_
    swap := ?_
    aux_sym_1635 := ?_
    aux_sym_4634 := ?_ }⟩
  · intro v v' j h0 h_step_51736 hu hj hc
    have hg := good v j h0 hu hj
    exact (aux_sym_5264 (y := line v j) ⟨hg.1, by rw [hg.2, h_step_2819 v v' j h0 h_step_51736 hc]⟩).symm
  · intro a j h0 ha hj
    exact aux_sym_5264 (base lim p m Ω κ X O a j h0 ha hj)
  · intro g v j h0 hu hj hg0 hgh
    exact (aux_sym_5264 (move p m Ω κ X O g v j _ h0 hg0 hgh (good v j h0 hu hj))).symm
  · intro a t v j ha h0 hu hj
    obtain ⟨y', hy', ht⟩ := aux_sym_2624 lim cancel h_step_23952 p m Ω κ X O a t v j _ ha h0 hj
        (good v j h0 hu hj)
    rw [aux_sym_5264 hy']
    exact ht
  · intro g i v j h0 hi hu hj hg
    obtain ⟨y, hy, hs⟩ := h_step_23694 i v hu h0 hi h0 hi j hj
    rw [aux_sym_5264 hy]
    exact hs g hg
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).1
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).2

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs4096

theorem aux_lem_11715 : auxDef_6100 := by
  intro L _ x y h
  obtain ⟨hxy, hyx⟩ := h
  ext a
  have h₁ := hxy a
  have h₂ := hyx a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

namespace AuxNs5817

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {X : AuxNs2134 m Ω κ}

theorem finsupp_lem_71 {N : aux_sym_10453 p m} (h : AuxNs6004 1 0 N) : AuxNs5223 (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using SubmoduleLinearMapNs7.finsupp_lem_19 (N' := ⊥) le bot_le 1
  · have line : aux_sym_251 (aux_sym_253 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ aux_sym_251 (aux_sym_253 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line,
          (SubmoduleLinearMapNs7.aux_lem_27577 (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact SubmoduleLinearMapNs7.finsupp_lem_19 inf_le_left le_rfl 1

theorem aux_lem_20718 {x : Ω.F} (hx : X.Over {N | AuxNs6004 1 0 N} x) : (X.aux_sym_1545 0).AuxNs5301 x := by
  have aux_sym_10934 := hx Ω (AuxStruct26.Hom.aux_decl_6 Ω.toAuxStruct26) (aux_sym_3844.AuxNs2400.aux_decl_6 Ω) (X.aux_sym_1545 0) fun N hN =>
    X.aux_lem_28082 hN.aux_sym_2611 (finsupp_lem_71 hN)
  have aux_sym_1626 : aux_sym_2222 (aux_sym_3844.AuxNs2400.aux_decl_6 Ω) x = x := aux_sym_6440.ext rfl
  rwa [aux_sym_1626] at aux_sym_10934

theorem aux_lem_21999 (k : ℕ) : (X.aux_sym_1545 0).AuxNs5301 (X.ζ (aux_decl_292 (aux_sym_253 0) k)) := by
  have aux_sym_5556 := SubmoduleLinearMapNs7.finsupp_lem_19 (p := p) (m := m) (N := ⊥) bot_le
      (SubmoduleLinearMapNs7.aux_le_lem_8723 (aux_sym_253 0) k) 1
  rw [bot_sup_eq] at aux_sym_5556
  exact X.aux_lem_28082 (.inl (aux_lem_21026 _ _)) aux_sym_5556

end AuxNs5817

open AuxNs5817 in
theorem aux_lem_10283 : AuxNs5817 := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : aux_sym_6440.aux_sym_9799 (X.ζ (aux_sym_251 (aux_sym_253 0))) (X.aux_sym_1545 0).aux_sym_9054 := X.aux_eq_lem_13061 0 ▸ (X.aux_sym_1545 0).aux_sym_2786
  have aux_sym_4535 := (X.aux_sym_1545 0).aux_sym_2786.aux_lem_29127 (aux_lem_20718 hx) (aux_lem_21999 k)
  have aux_sym_8226 := (X.aux_sym_1545 0).aux_sym_2786.aux_lem_29127 (aux_lem_20718 hy) (aux_lem_21999 k)
  rw [X.aux_eq_lem_13061 0] at aux_sym_4535 aux_sym_8226
  have aux_sym_3679 := h.aux_lem_114 hz aux_sym_4535 aux_sym_8226
  have sup : (⊥ : aux_sym_10453 p m) ⊔ aux_decl_292 (aux_sym_1256.aux_sym_53 1 0) k = aux_decl_292 (aux_sym_253 0) k := bot_sup_eq _
  rw [← sup] at aux_sym_3679
  have h_step_51741 := AuxNs2134.aux_lem_6169 (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy aux_sym_3679
  simpa [X.aux_sym_8186.bot, aux_sym_4274] using h_step_51741

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

section

open Filter Topology
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

private theorem i_inf_lem_5 (n : AuxNs5727 M) {ι : Type} (S : ι → M.Sub Unit)
    (h : ∀ i, n.AuxNs6352 (S i)) :
    n.AuxNs6352 (⨅ i, S i) := by
  obtain ⟨C, -, -, aux_sym_10934⟩ := n.aux_lem_32137
  refine (aux_sym_10934 _).1 (of_measurable_indicator_lem_2 fun E _ => ?_)
  refine le_iInf fun i => (AuxStruct26.Sub.aux_le_lem_3456 _ (iInf_le S i)).trans ?_
  exact aux_lem_24963 ((aux_sym_10934 (S i)).2 (h i)) _

private theorem i_inf_eq_of_tendsto_nhds_lem_2 {L : Type} [aux_sym_7861 L] (z : ℕ → aux_sym_6440 L) (w : aux_sym_6440 L) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (aux_sym_3679 : ∀ D, aux_sym_7087 (z D) w (e D)) (a : ℝ) :
    w.step a = ⨅ D, (z D).step (a - e D) := by
  refine le_antisymm (le_iInf fun D => (aux_sym_3679 D).2 a) ?_
  rw [w.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨D, hD⟩ := (he.eventually (gt_mem_nhds (half_pos (sub_pos.2 (Set.mem_Iio.1 hb))))).exists
  refine (iInf_le _ D).trans (((aux_sym_3679 D).1 (a - e D)).trans (w.anti ?_))
  linarith

private theorem aux_lem_32160 {p : ℕ} (hp : 1 < p) (n : AuxNs5727 M) {z : ℕ → M.F} {w : M.F}
    (hz : ∀ D, n.AuxNs5301 (z D)) (lim : eventuallyFilterDef_6 p z w) : n.AuxNs5301 w := by
  obtain ⟨c, hc⟩ := lim
  obtain ⟨D₀, h_step_19176⟩ := eventually_atTop.1 hc
  have pos : (1 : ℝ) < p := by exact_mod_cast hp
  have he : Tendsto (fun D : ℕ => |c| / (p : ℝ) ^ (D + D₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt pos).comp
        (tendsto_add_atTop_nat D₀))
  have aux_sym_3679 : ∀ D, aux_sym_7087 (z (D + D₀)) w (|c| / (p : ℝ) ^ (D + D₀)) := fun D =>
    (h_step_19176 _ (Nat.le_add_left D₀ D)).mono (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  intro a
  rw [i_inf_eq_of_tendsto_nhds_lem_2 (fun D => z (D + D₀)) w _ he aux_sym_3679 a]
  exact i_inf_lem_5 n _ fun D => hz (D + D₀) _

theorem aux_lem_24734 : primeDef_105 := by
  intro p _ m Ω κ X 𝒩 x y hx lim M Φ h n hn
  obtain ⟨c, hc⟩ := lim
  exact aux_lem_32160 (Fact.out : p.Prime).one_lt n (fun D => hx D M Φ h n hn)
    ⟨c, hc.mono fun D hD => (aux_iff_lem_240 h).2 hD⟩

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_253)

namespace AuxNs4152

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem of_list_lem_62 (u v : List (aux_sym_7019 p m × aux_sym_7932 p)) : wittListSumDef (u ++ v) = wittListSumDef u + wittListSumDef v := by
  simp [wittListSumDef, List.map_append, List.sum_append]

theorem sum_eq_of_list_lem_14 {ι : Type} (L : List ι) (f : ι → List (aux_sym_7019 p m × aux_sym_7932 p)) :
    wittListSumDef (L.flatMap f) = (L.map fun i => wittListSumDef (f i)).sum := by
  induction L with
  | nil => simp [wittListSumDef]
  | cons a L ih => simp [List.flatMap_cons, of_list_lem_62, ih]

theorem zmod_finsupp_lem (l c : ℕ) (hc : c < m + 1) :
    auxDef_546 (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : aux_sym_7019 p m) =
        Finsupp.single l ((p : AuxNs265 p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold auxDef_546
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]

def zmodListDef (l : ℕ) (t : ℕ → aux_sym_7932 p) (n : ℕ) : List (aux_sym_7019 p m × aux_sym_7932 p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)

theorem witt_finsupp_lem_2 (l : ℕ) (t : ℕ → aux_sym_7932 p) (n : ℕ) (hn : n ≤ m + 1) :
    wittListSumDef (zmodListDef (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n,
          (p : AuxNs265 p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [zmodListDef, wittListSumDef]
  | succ n ih =>
    have hlast := zmod_finsupp_lem (p := p) (m := m) l n (by omega)
    rw [zmodListDef, List.range_succ, List.map_append, of_list_lem_62, ← zmodListDef, ih (by omega),
      Finset.sum_range_succ, Finsupp.single_add]
    simp only [wittListSumDef, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]

end AuxNs4152

open AuxNs4152 in
theorem aux_lem_26814 : AuxNs4152 := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => zmodListDef l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, zmodListDef,
        List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have h_step_17229 : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [h_step_17229]
  · intro l
    rw [sum_eq_of_list_lem_14, Finset.sum_map_toList w.support fun i =>
        wittListSumDef (zmodListDef (m := m) i (t i) (m + 1))]
    simp only [witt_finsupp_lem_2 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end
