import Proofs.Topology.ZmodPrimeEventually2

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.G
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_4249.AuxNs4096 (aux_sym_7815 aux_sym_2678 AuxStruct286)

namespace CoprimeEventuallyNs2
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def AuxNs177 {A : Type} [Zero A] (x : AuxNs470 dep A) : Prop := x.y = 0 ∧ x.s ≤ x.t ∧ x.AuxNs11

section Fix
variable (s : AuxStruct286) {A : Type} [Zero A]

theorem aux_sym_2242 (β : aux_sym_788 dep) (α : ℝ) : AuxNs177 (AuxStruct286.aux_sym_10069 dep β α : AuxNs470 dep A) :=
  ⟨rfl, le_rfl, .inl (by simp [AuxStruct286.aux_sym_10069])⟩

theorem aux_lem_4131 (β : aux_sym_788 dep) : (AuxStruct286.aux_sym_1920 dep s β : aux_sym_7815 (AuxNs470 dep A)).AuxNs366 AuxNs177 :=
  ⟨aux_sym_2242 .., rfl, by simp [Pi.le_def], .inr (by simp)⟩

theorem of_nnreal_lem_297 {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) (hd : 0 < dep l) (γ : ℝ) :
    AuxNs177 (AuxStruct286.aux_sym_23 dep s ω γ : AuxNs470 dep A) := by
  exact ⟨rfl, by simp [AuxStruct286.aux_sym_23, Pi.le_def], .inr fun e => hl (congrFun e ⟨(l, 0), hd⟩ :)⟩

theorem aux_lem_27610 (β₀ : aux_sym_788 dep) : (AuxStruct286.M dep s : aux_sym_7815 (AuxNs470 dep A)).AuxNs366 AuxNs177 := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β₀)
  unfold aux_sym_5167.G.AuxStruct286.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · exact (aux_sym_7815.iff_of_list_lem_6 ..).2 ⟨aux_lem_4131 .., List.forall_mem_map.2 fun _ _ => aux_lem_4131 ..⟩

theorem aux_lem_27318 (β₀ : aux_sym_788 dep) : (AuxStruct286.AuxStruct4 dep s : aux_sym_7815 (AuxNs470 dep A)).AuxNs366 AuxNs177 :=
  ⟨aux_lem_27610 s β₀, (aux_sym_7815.aux_lem_4021 ..).2 ⟨of_nnreal_lem_297 s (l := aux_sym_788.aux_sym_73 β₀) (by simp) (Nat.lt_of_le_of_lt (Nat.zero_le _) β₀.2) 1,
    List.forall_mem_map.2 fun _ _ => aux_sym_2242 ..⟩⟩
end Fix

theorem aux_lem_22224 {R : AuxNs6363} {u v : ℕ → ℕ} (h : (aux_sym_360.fin u).AuxNs5081 R (.fin v)) : (aux_sym_360.fin v).AuxNs5081 R (.fin u) := by
  show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (v i) (u i)
  exact (show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i) from h).mono fun _ hc => hc.symm

theorem list_sum_eq_lem_6 {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← list_sum_eq_lem_6 F l]; simp

section AuxNs1686
variable {X : aux_sym_2678} {R : AuxNs6363} {τ : ι → ℝ≥0} (W : AuxNs4822 dep X R τ) (s : AuxStruct286)

theorem aux_sym_4299 {V : Type} (Y : V → ι → auxDef_283) (x : aux_sym_7815 (AuxNs4792 ι V)) :
    W.eval s Y x = x.eval fun a => W.eval s Y (.atom a) := aux_sym_7815.eval_eq_lem_132 _ _ _

theorem aux_lem_1510 {V : Type} (Y : V → ι → auxDef_283) (z : V) (T : Finset ι) (θ : ℝ) :
    W.eval s Y (.atom (.t z T θ)) = (AuxStruct286.M dep s (V := ι → auxDef_283)).eval W.val ⊓
      W.val (AuxStruct286.aux_sym_3679 dep s (Y z) T θ) ⊔ (AuxStruct286.AuxStruct4 dep s (V := ι → auxDef_283)).eval W.val := rfl

theorem eval_le_lem_28 {V : Type} (Y : V → ι → auxDef_283) (x : aux_sym_7815 (AuxNs4792 ι V)) :
    W.eval s Y x ≤ (AuxStruct286.M dep s (V := ι → auxDef_283)).eval W.val := by
  induction x with
  | atom a => cases a <;> exact sup_le inf_le_left inf_le_left
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem eval_le_lem_4 (β : aux_sym_788 dep) :
    (AuxStruct286.M dep s (V := ι → auxDef_283)).eval W.val ≤ W.val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold aux_sym_5167.G.AuxStruct286.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · rename_i β' l h
    rw [h] at hm
    have key := (aux_sym_7815.eval_iff_of_list_lem W.val).1
      (le_refl ((aux_sym_7815.listDef_6 (AuxStruct286.aux_sym_1920 dep s β') (l.map (AuxStruct286.aux_sym_1920 dep s))).eval W.val))
    rcases List.mem_cons.1 hm with rfl | hl
    · exact key.1.trans inf_le_right
    · exact (key.2 _ (List.mem_map_of_mem hl)).trans inf_le_right

theorem eval_le_of_nnreal_lem_2 (t : aux_sym_788 dep → ℝ≥0) : (AuxStruct286.M dep s (V := ι → auxDef_283)).eval W.val ≤ W.val ⟨0, 0, t, 0⟩ :=
  W.corner t _ fun β => eval_le_lem_4 W s β

theorem eval_mem_lem_5 {z} (hz : AuxNs331 R τ z) {x : aux_sym_7815 (AuxNs470 dep (ι → auxDef_283))} (hx : x.AuxNs366 AuxNs177) :
    x.eval W.val ∈ W.Tight z := by
  refine aux_sym_7815.AuxNs366.aux_lem_80 _ (W.fld_2105 z hz) (W.fld_1161 z hz) (hx.mono ?_)
  rintro ⟨y, σ, t, β⟩ ⟨rfl, hst, hp⟩
  rw [← W.val_inv z σ t β hz hst]
  exact W.aux_sym_1162 ⟨z, σ, t, β⟩ hz hp

theorem of_finset_lem_325 {z : ι → auxDef_283} {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    (AuxStruct286.aux_sym_3679 dep s z T θ).AuxNs11 :=
  .inl fun e => by
    have h1 : (if l ∈ T then (1 : ℝ≥0) else 0) = 0 := congrFun e ⟨(l, 0), hd⟩
    rw [if_pos hl] at h1
    exact one_ne_zero h1

theorem mem_of_finset_lem_18 {z : ι → auxDef_283} (hz : AuxNs331 R τ z) {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    W.val (AuxStruct286.aux_sym_3679 dep s z T θ) ∈ W.Tight z :=
  W.aux_sym_1162 _ hz (of_finset_lem_325 s hl hd θ)

section aux_sym_6119
variable {W} {u : ℕ → ℕ} {g : ℝ} (hu : (aux_sym_360.fin u).AuxNs149 R) (hg : 0 ≤ g)
include hu hg

theorem aux_le_lem_6890 {S S' : W.𝔏} (h : S ≤ S') : W.aux_sym_9982 u g S S' ≤ 0 := by
  simpa only [AuxStruct315.aux_sym_7315 h, mul_zero] using W.aux_sym_1447 u g S S' hu hg

theorem aux_le_lem_1771 {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) (S' : W.𝔏) : W.aux_sym_9982 u g S₁ S' ≤ W.aux_sym_9982 u g S₂ S' := by
  linarith [W.aux_sym_7907 u g S₁ S₂ S' hu hg, aux_le_lem_6890 hu hg h]

theorem aux_le_lem_2205 (S : W.𝔏) {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) : W.aux_sym_9982 u g S S₂ ≤ W.aux_sym_9982 u g S S₁ := by
  linarith [W.aux_sym_7907 u g S S₁ S₂ hu hg, aux_le_lem_6890 hu hg h]
end aux_sym_6119

theorem aux_le_lem_3314 {V : Type} (Y : V → ι → auxDef_283) (z o : V) {ϖ : ι} (h_step_32633 : dep ϖ = 1) (β₀ : aux_sym_788 dep)
    (h0 : AuxNs331 R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (aux_sym_360.fin u).AuxNs149 R)
    (hd : 0 < (aux_sym_360.fin u).depth R) (h2 : 2 * (aux_sym_360.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : AuxNs331 R τ (Y z))
    (e : Y z ϖ = aux_sym_2745 u) :
    W.aux_sym_9982 u (g * s.N) (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) ≤ 0 := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.aux_sym_2120.le
  have hϖ : 0 < dep ϖ := by omega
  have h_step_55869 : ϖ ∈ ({ϖ} : Finset ι) := Finset.mem_singleton_self ϖ
  have steps : W.aux_sym_9982 u (g * s.N) (W.val (AuxStruct286.aux_sym_3679 dep s (Y z) {ϖ} θ))
      (W.val (AuxStruct286.aux_sym_3679 dep s 0 {ϖ} (g + θ))) ≤ 0 := by
    have := W.con u (g * s.N) (Y z) (fun β => if aux_sym_788.aux_sym_73 β ∈ ({ϖ} : Finset ι) then 1 else 0)
      ((aux_sym_5 dep {ϖ} : ℝ) * s.A - θ * s.N) ϖ h_step_32633 hu hd h2 hG hz e fun β => by simp only [Finset.mem_singleton]
    rwa [show (aux_sym_5 dep {ϖ} : ℝ) * s.A - θ * s.N - g * s.N = aux_sym_5 dep {ϖ} * s.A - (g + θ) * s.N by ring] at this
  rw [aux_lem_1510 W s, aux_lem_1510 W s, ho]
  have aux_sym_4872 : ∀ {w}, AuxNs331 R τ w → (AuxStruct286.M dep s (V := ι → auxDef_283)).eval W.val ∈ W.Tight w :=
    fun hw => eval_mem_lem_5 W hw (aux_lem_27610 s β₀)
  have h_step_15089 : ∀ {w}, AuxNs331 R τ w → (AuxStruct286.AuxStruct4 dep s (V := ι → auxDef_283)).eval W.val ∈ W.Tight w :=
    fun hw => eval_mem_lem_5 W hw (aux_lem_27318 s β₀)
  set M := (AuxStruct286.M dep s (V := ι → auxDef_283)).eval W.val
  set O := (AuxStruct286.AuxStruct4 dep s (V := ι → auxDef_283)).eval W.val
  set h_step_42083 := W.val (AuxStruct286.aux_sym_3679 dep s (Y z) {ϖ} θ)
  set Y' := W.val (AuxStruct286.aux_sym_3679 dep s 0 {ϖ} (g + θ))
  have split := W.aux_sym_3769 u _ (Y z) (M ⊓ Y' ⊔ O) hu hG hz (M ⊓ h_step_42083)
    (W.fld_1161 _ hz _ (aux_sym_4872 hz) _ (mem_of_finset_lem_18 W s hz h_step_55869 hϖ θ)) O (h_step_15089 hz)
  have meet := W.aux_sym_1935 u _ 0 (M ⊓ h_step_42083) hu hG h0 M (aux_sym_4872 h0) Y' (mem_of_finset_lem_18 W s h0 h_step_55869 hϖ _)
  linarith [aux_le_lem_6890 hu hG (le_sup_right : O ≤ M ⊓ Y' ⊔ O), aux_le_lem_6890 hu hG (inf_le_left : M ⊓ h_step_42083 ≤ M),
    aux_le_lem_2205 hu hG (M ⊓ h_step_42083) (le_sup_left : M ⊓ Y' ≤ M ⊓ Y' ⊔ O),
    aux_le_lem_1771 hu hG (inf_le_right : M ⊓ h_step_42083 ≤ h_step_42083) Y']

theorem aux_sym_195 {V : Type} (Y : V → ι → auxDef_283) (z o : V) {ϖ : ι} (h_step_32633 : dep ϖ = 1) (β₀ : aux_sym_788 dep)
    (h0 : AuxNs331 R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (aux_sym_360.fin u).AuxNs149 R)
    (hd : 0 < (aux_sym_360.fin u).depth R) (h2 : 2 * (aux_sym_360.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : AuxNs331 R τ (Y z))
    (e : Y z ϖ = aux_sym_2745 u) {S P K : W.𝔏} (aux_sym_8983 : P ∈ W.Tight 0)
    (h_step_15089 : W.eval s Y (.atom (.t o {ϖ} (g + θ))) ∈ W.Tight 0)
    (aux_sym_7290 : P ⊓ W.eval s Y (.atom (.t o {ϖ} (g + θ))) ≤ K) :
    W.aux_sym_9982 u (g * s.N) S K ≤
      (aux_sym_360.fin u).depth R * (g * s.N) * (AuxStruct315.rel S P + AuxStruct315.rel S (W.eval s Y (.atom (.t z {ϖ} θ)))) := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.aux_sym_2120.le
  have con := aux_le_lem_3314 W s Y z o h_step_32633 β₀ h0 ho θ hu hd h2 hg hz e
  linarith [aux_le_lem_2205 hu hG S aux_sym_7290, W.aux_sym_1935 u _ 0 S hu hG h0 P aux_sym_8983 _ h_step_15089, W.aux_sym_1447 u _ S P hu hG,
    W.aux_sym_7907 u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) hu hG,
    W.aux_sym_1447 u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) hu hG]
end AuxNs1686
end CoprimeEventuallyNs2

theorem aux_lem_32936 (X : aux_sym_2678) : AuxNs2484 X := by
  intro R ι _ _ dep τ W s k V Y o small r aux_sym_8036 h_step_32633 hτ hadm h_step_33655 h_step_41736 hS hK hω aux_sym_7039 h_step_38512
  have h_step_4003 : ∀ l, 0 < dep l := fun l => (h_step_32633 l).1
  obtain ⟨l₀⟩ := aux_sym_8036
  have β₀ : aux_sym_788 dep := ⟨(l₀, 0), h_step_4003 l₀⟩
  have h0 : AuxNs331 R τ 0 := by rw [← h_step_33655]; exact hadm o
  have hN := s.aux_sym_2120
  have h_step_53533 : ∀ a : AuxNs4792 ι V, a.AuxNs149 k → a.AuxStruct101 small → W.eval s Y (.atom a) ∈ W.Tight 0 := by
    rintro (⟨v, T, θ⟩ | ⟨ω, γ⟩) ok aux_sym_7472
    · obtain ⟨⟨l, hl⟩, -, -⟩ := ok
      rw [CoprimeEventuallyNs2.aux_lem_1510 W s]
      exact W.fld_2105 0 h0 _ (W.fld_1161 0 h0 _ (CoprimeEventuallyNs2.eval_mem_lem_5 W h0 (CoprimeEventuallyNs2.aux_lem_27610 s β₀)) _
        (W.aux_sym_11002 (AuxStruct286.aux_sym_3679 dep s (Y v) T θ) (h_step_41736 v aux_sym_7472) (CoprimeEventuallyNs2.of_finset_lem_325 s hl (h_step_4003 l) θ))) _
        (CoprimeEventuallyNs2.eval_mem_lem_5 W h0 (CoprimeEventuallyNs2.aux_lem_27318 s β₀))
    · obtain ⟨-, ⟨l, hl⟩, -, -⟩ := ok
      have h_step_17229 : ω l ≠ 0 := fun e => by rw [e] at hl; norm_num at hl
      exact CoprimeEventuallyNs2.eval_mem_lem_5 W h0 (x := AuxStruct286.S dep s (auxDef_14061 Y (.c ω γ)))
        ⟨⟨CoprimeEventuallyNs2.aux_lem_27610 s β₀, CoprimeEventuallyNs2.of_nnreal_lem_297 s h_step_17229 (h_step_4003 l) γ⟩, CoprimeEventuallyNs2.aux_lem_27318 s β₀⟩
  have aux_sym_8043 : ∀ x : aux_sym_7815 (AuxNs4792 ι V), x.AuxNs366 (fun a => a.AuxNs149 k ∧ a.AuxStruct101 small) → W.eval s Y x ∈ W.Tight 0 :=
    fun x hx => by
      rw [CoprimeEventuallyNs2.aux_sym_4299 W s Y x]
      exact aux_sym_7815.AuxNs366.aux_lem_80 _ (W.fld_2105 0 h0) (W.fld_1161 0 h0) (hx.mono fun a ha => h_step_53533 a ha.1 ha.2)
  obtain ⟨hKc, h_step_2991⟩ := (aux_sym_7815.aux_lem_4021 _ _ _).1 hK
  obtain ⟨-, ⟨h_step_45730, h_step_33365⟩, h_step_29846, -⟩ := hKc.1
  have aux_sym_3848 : r.ω ≠ 0 := fun e => by rw [e] at h_step_33365; norm_num at h_step_33365
  obtain ⟨⟨h_step_48776, h_step_10141⟩, -, -⟩ := hS
  have hz := hadm r.z
  have aux_sym_569 : W.eval s Y r.S ∈ W.Tight (Y r.z) := by
    show W.eval s Y (.atom (.t r.z r.T r.θ)) ∈ _
    rw [CoprimeEventuallyNs2.aux_lem_1510 W s]
    exact W.fld_2105 _ hz _ (W.fld_1161 _ hz _ (CoprimeEventuallyNs2.eval_mem_lem_5 W hz (CoprimeEventuallyNs2.aux_lem_27610 s β₀)) _
      (CoprimeEventuallyNs2.mem_of_finset_lem_18 W s hz h_step_10141 (h_step_4003 h_step_48776) _)) _ (CoprimeEventuallyNs2.eval_mem_lem_5 W hz (CoprimeEventuallyNs2.aux_lem_27318 s β₀))
  have hsup := (aux_sym_7815.eval_iff_of_list_lem_2 (fun a => W.eval s Y (.atom a)) (x₀ := aux_sym_7815.atom (AuxNs4792.c r.ω r.γ))
    (l := r.pl.map fun f => f.P ⊓ aux_sym_7815.atom (AuxNs4792.t o {f.ϖ} (f.g + r.θ)))
    (b := (r.K o).eval fun a => W.eval s Y (.atom a))).1 le_rfl
  have hc : W.eval s Y (.atom (.c r.ω r.γ)) ≤ W.eval s Y (r.K o) := by
    rw [CoprimeEventuallyNs2.aux_sym_4299 W s Y (r.K o)]
    exact hsup.1
  have h_step_1091 : (W.eval s Y r.S ⊔ W.eval s Y (r.K o)) ⊓ W.val ⟨0, 0, fun β => r.ω (aux_sym_788.aux_sym_73 β), r.γ * s.N⟩ ≤
      W.eval s Y (r.K o) :=
    ((inf_le_inf_right _ (sup_le (CoprimeEventuallyNs2.eval_le_lem_28 W s Y _) (CoprimeEventuallyNs2.eval_le_lem_28 W s Y _))).trans
      (le_sup_left : _ ≤ W.eval s Y (.atom (.c r.ω r.γ)))).trans hc
  have aux_sym_9193 : Pairwise fun f f' : Fin r.pl.length =>
      (aux_sym_360.fin (auxDef_8869 Y r.z r.pl[f].ϖ)).AuxNs5081 R (.fin (auxDef_8869 Y r.z r.pl[f'].ϖ)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_getElem.1 h_step_38512 i j i.2 j.2 h
    · exact CoprimeEventuallyNs2.aux_lem_22224 (List.pairwise_iff_getElem.1 h_step_38512 j i j.2 i.2 h)
  have L := W.aux_sym_8576 (κ := Fin r.pl.length) (fun f => auxDef_8869 Y r.z r.pl[f].ϖ)
    (fun f => r.pl[f].g * s.N) (Y r.z) r.ω (r.γ * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o))
    (fun f => ⟨(aux_sym_7039 _ (List.getElem_mem f.2)).2.2.2.1, mul_nonneg (aux_sym_7039 _ (List.getElem_mem f.2)).2.1 hN.le⟩)
    aux_sym_9193 hz hω aux_sym_3848 (mul_nonneg h_step_29846 hN.le) aux_sym_569 (aux_sym_8043 _ hK)
    ((CoprimeEventuallyNs2.eval_le_lem_28 W s Y _).trans (CoprimeEventuallyNs2.eval_le_of_nnreal_lem_2 W s _)) h_step_1091
  have aux_sym_7738 : ∀ f : Fin r.pl.length, W.aux_sym_9982 (auxDef_8869 Y r.z r.pl[f].ϖ) (r.pl[f].g * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (aux_sym_360.fin (auxDef_8869 Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) *
        (AuxStruct315.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          AuxStruct315.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) := by
    intro f
    have mem : r.pl[f] ∈ r.pl := List.getElem_mem f.2
    obtain ⟨aux_sym_1538, hg, hpos, h_step_6258, h_step_38723, h2⟩ := aux_sym_7039 _ mem
    have h_step_25143 := h_step_2991 _ (List.mem_map_of_mem mem)
    have e : Y r.z r.pl[f].ϖ = aux_sym_2745 (auxDef_8869 Y r.z r.pl[f].ϖ) :=
      funext fun i => (Int.toNat_of_nonneg (hpos i).le).symm
    have aux_sym_7290 : W.eval s Y r.pl[f].P ⊓ W.eval s Y (.atom (.t o {r.pl[f].ϖ} (r.pl[f].g + r.θ))) ≤ W.eval s Y (r.K o) := by
      rw [CoprimeEventuallyNs2.aux_sym_4299 W s Y r.pl[f].P, CoprimeEventuallyNs2.aux_sym_4299 W s Y (r.K o)]
      exact hsup.2 _ (List.mem_map_of_mem mem)
    exact CoprimeEventuallyNs2.aux_sym_195 W s Y r.z o aux_sym_1538 β₀ h0 h_step_33655 r.θ h_step_6258 h_step_38723 h2 hg hz e (aux_sym_8043 _ h_step_25143.1) (aux_sym_8043 _ h_step_25143.2) aux_sym_7290
  have L2 := L.trans (Finset.sum_le_sum fun f _ => aux_sym_7738 f)
  have e1 : ∑ f : Fin r.pl.length, (aux_sym_360.fin (auxDef_8869 Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) =
      (r.pl.map fun f => (aux_sym_360.fin (auxDef_8869 Y r.z f.ϖ)).depth R * f.g).sum * s.N := by
    rw [← CoprimeEventuallyNs2.list_sum_eq_lem_6 (fun f => (aux_sym_360.fin (auxDef_8869 Y r.z f.ϖ)).depth R * f.g) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  have e2 : ∑ f : Fin r.pl.length, (aux_sym_360.fin (auxDef_8869 Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) *
        (AuxStruct315.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          AuxStruct315.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) =
      (r.pl.map fun f => (aux_sym_360.fin (auxDef_8869 Y r.z f.ϖ)).depth R * f.g *
        (AuxStruct315.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          AuxStruct315.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N := by
    rw [← CoprimeEventuallyNs2.list_sum_eq_lem_6 (fun f => (aux_sym_360.fin (auxDef_8869 Y r.z f.ϖ)).depth R * f.g *
        (AuxStruct315.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          AuxStruct315.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [e1, e2] at L2
  refine le_of_mul_le_mul_right ?_ hN
  linarith

end aux_sym_5167.G
