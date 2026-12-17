module

public import Proofs.Measure.MeasureSubmoduleLinearMap8
import Proofs.Submodule.SubmoduleLinearMapIdealEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}

namespace AuxNs2134
def Over (𝒩 : Set (aux_sym_10453 p m)) (x : Ω.F) : Prop :=
  ∀ (M : aux_sym_3844.{0} (aux_sym_7932 p)) (Φ : Ω.toAuxStruct26.Hom M.toAuxStruct26) (h : aux_sym_3844.AuxNs2400 Φ) (n : AuxNs5727 M),
    (∀ N ∈ 𝒩, n.AuxNs5301 (aux_sym_2222 h (X.ζ N))) → n.AuxNs5301 (aux_sym_2222 h x)
def AuxNs5588 (𝒩 : Set (aux_sym_10453 p m)) (φ : aux_sym_340 Ω) : Prop :=
  ∀ (M : aux_sym_3844.{0} (aux_sym_7932 p)) (Φ : Ω.toAuxStruct26.Hom M.toAuxStruct26) (h : aux_sym_3844.AuxNs2400 Φ) (n : AuxNs5727 M),
    (∀ N ∈ 𝒩, n.AuxNs5301 (aux_sym_2222 h (X.ζ N))) → n.AuxNs4985 (algHomDef_149 Φ φ)
variable {X} {𝒩 h_step_36069 : Set (aux_sym_10453 p m)} {x y : Ω.F} {φ ψ : aux_sym_340 Ω} {c : ℝ}
theorem Over.zeta {N : aux_sym_10453 p m} (h : N ∈ 𝒩) : X.Over 𝒩 (X.ζ N) := fun _ _ _ _ hn => hn N h
theorem Over.box (h : X.Over 𝒩 x) (h' : X.Over 𝒩 y) : X.Over 𝒩 (x ⊞₂ y) := fun M Φ l n hn => by
  rw [aux_sym_2222, aux_sym_3844.aux_sym_1736]
  exact n.aux_sym_2786.aux_lem_29127 (h M Φ l n hn) (h' M Φ l n hn)
theorem Over.aux_sym_256 : X.Over 𝒩 0 := fun M Φ l n _ => by
  rw [aux_sym_2222, aux_sym_3844.aux_eq_zero_lem_1355, ← aux_sym_10020.nnreal_eq_zero_lem_2 n.up]
  exact n.aux_sym_2786.aux_sym_5039 n.aux_sym_2786.aux_sym_5519 0
theorem Over.aux_sym_303 {u : (aux_sym_340 Ω)ˣ} (hu : X.AuxNs5588 𝒩 u.1) (h : X.Over 𝒩 x) : X.Over 𝒩 (auxDef_4375 u • x) :=
  fun M Φ l n hn => by
    rw [aux_eq_lem_3124]
    exact AuxNs5727.AuxNs4985.aux_sym_10934 (hu M Φ l n hn) (h M Φ l n hn)
theorem AuxNs5588.aux_sym_62 : X.AuxNs5588 𝒩 1 := fun M Φ l n _ f => by
  rw [map_one]
  exact Commute.one_right _
theorem AuxNs5588.mul (h : X.AuxNs5588 𝒩 φ) (h' : X.AuxNs5588 𝒩 ψ) : X.AuxNs5588 𝒩 (φ * ψ) := fun M Φ l n hn => by
  rw [map_mul]
  exact (h M Φ l n hn).mul (h' M Φ l n hn)
theorem AuxNs5588.aux_decl_130 {u : (aux_sym_340 Ω)ˣ} (h : X.AuxNs5588 𝒩 u.1) : X.AuxNs5588 𝒩 u⁻¹.1 :=
  fun M Φ l n hn => AuxNs5727.AuxNs4985.aux_decl_130 (u := Units.map (algHomDef_149 Φ).toMonoidHom u) (h M Φ l n hn)
theorem AuxNs5588.aux_sym_262 {N : AuxNs5727 Ω} (h : X.Over 𝒩 N.up) (h' : X.Over 𝒩 N.aux_sym_9054) (f : ℝ → aux_sym_7932 p) : X.AuxNs5588 𝒩 (N.aux_sym_262 f) :=
  fun M Φ l n hn => by
    rw [N.aux_eq_lem_3593 l]
    exact AuxNs5727.aux_lem_32259 (m := N.map l) (h M Φ l n hn) (h' M Φ l n hn) f
private theorem aux_eq_lem_5513 (k k' : ℕ →₀ ℤ) : (X.aux_decl_439 (k + k')).up = (X.aux_decl_439 k).up ⊞₂ (X.aux_decl_439 k').up := by
  have add : aux_sym_378 (k + k') = aux_sym_378 k + aux_sym_378 k' := funext fun v =>
    Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [Int.cast_add, add_mul]
  refine .trans (congrArg X.C.aux_sym_5807 ?_) (X.C.aux_lem_8687 _ _)
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (.of_eq add)
private theorem aux_eq_zero_lem_1570 : (X.aux_decl_439 0).up = 0 := by
  refine .trans (congrArg X.C.aux_sym_5807 ?_) X.C.aux_sym_621
  have zero : aux_sym_378 0 = 0 := funext fun v => Finsupp.sum_zero_index
  exact Lp.ext ((MemLp.coeFn_toLp _).trans ((EventuallyEq.of_eq zero).trans (Lp.coeFn_zero ℝ 2 X.C.ν).symm))
private theorem aux_eq_lem_11628 (k : ℕ →₀ ℤ) : (X.aux_decl_439 (-k)).up = (X.aux_decl_439 k).aux_sym_9054 := by rw [aux_eq_lem_7508]; rfl
private def auxDef_7630 (X : AuxNs2134 m Ω κ) (𝒩 : Set (aux_sym_10453 p m)) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | X.Over 𝒩 (X.aux_decl_439 k).up ∧ X.Over 𝒩 (X.aux_decl_439 (-k)).up}
  zero_mem' := by rw [Set.mem_ofPred_eq, neg_zero, aux_eq_zero_lem_1570]; exact ⟨.aux_sym_256, .aux_sym_256⟩
  add_mem' h h' := by rw [Set.mem_ofPred_eq, neg_add, aux_eq_lem_5513, aux_eq_lem_5513]; exact ⟨h.1.box h'.1, h.2.box h'.2⟩
  neg_mem' h := by rw [Set.mem_ofPred_eq, neg_neg]; exact h.symm
theorem aux_lem_21020 {k : ℕ →₀ ℤ} (h : ∀ l, k l ≠ 0 → aux_sym_251 (aux_sym_253 l) ∈ 𝒩 ∧ hyp 1 l ∈ 𝒩) :
    X.Over 𝒩 (X.aux_decl_439 k).up ∧ X.Over 𝒩 (X.aux_decl_439 k).aux_sym_9054 := by
  rw [← aux_eq_lem_11628]
  change k ∈ auxDef_7630 X 𝒩
  rw [← Finsupp.sum_single k]
  refine sum_mem fun l hl => ?_
  obtain ⟨line, off⟩ := h l (Finsupp.mem_support_iff.1 hl)
  rw [← mul_one (k l), ← smul_eq_mul, ← Finsupp.smul_single]
  refine (auxDef_7630 X 𝒩).zsmul_mem ⟨?_, ?_⟩ _
  · exact X.aux_eq_lem_13061 l ▸ Over.zeta line
  · rw [aux_eq_lem_11628]
    exact X.aux_eq_lem_3632 l ▸ Over.zeta off

private theorem aux_le_lem_2912 (X : AuxNs2134 m Ω κ) (g : aux_sym_2902 p m) (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ (M : aux_sym_3844.{0} (aux_sym_7932 p)) (Φ : Ω.toAuxStruct26.Hom M.toAuxStruct26) (h : aux_sym_3844.AuxNs2400 Φ) (n : AuxNs5727 M),
      (∀ N ∈ {N | AuxNs6004 g l N}, n.AuxNs5301 (aux_sym_2222 h (X.ζ N))) ∧
      ∀ {N : aux_sym_10453 p m} {x : Ω.F}, N.FG → N ≤ hyp g l → X.Over {N | AuxNs6004 g l N} x → n.AuxNs5301 (aux_sym_2222 h (x ⊞₂ X.ζ N)) ∧
        aux_sym_2222 h (x ⊞₂ X.ζ (N ⊔ aux_decl_292 (aux_sym_1256.aux_sym_53 g l) j)) = aux_sym_2222 h (x ⊞₂ X.ζ N) ⊞₂ n.up := by
  obtain ⟨M, Φ, h, o, aux_sym_2786, aux_sym_10934⟩ := X.aux_sym_5985 g l j hj
  let n : AuxNs5727 M := ⟨aux_sym_2222 h (X.ζ (aux_decl_292 (aux_sym_1256.aux_sym_53 g l) j)), o, aux_sym_2786⟩
  have off : ∀ N ∈ {N | AuxNs6004 g l N}, n.AuxNs5301 (aux_sym_2222 h (X.ζ N)) := fun N hN => aux_sym_10934 N (.inr hN)
  refine ⟨M, Φ, h, n, off, fun {N x} hN hN' hx => ⟨(hx.box (.zeta (.inl ⟨hN, hN'⟩))) M Φ h n off, ?_⟩⟩
  rw [X.aux_eq_lem_8038 (.inl hN) (.inl (aux_lem_21026 _ _)) (SubmoduleLinearMapNs7.aux_lem_6106 hN' j)]
  simp only [aux_sym_2222, aux_sym_3844.aux_sym_1736]
  exact (n.aux_sym_2786.aux_eq_lem_3409 (hx M Φ h n off) (off N (.inl ⟨hN, hN'⟩))).symm
section aux_sym_4644
variable {g : aux_sym_2902 p m} {l j : ℕ} (hj : j ≤ m + 1) {N : aux_sym_10453 p m} (hN : N.FG) (hN' : N ≤ hyp g l)
  (hx : X.Over {N | AuxNs6004 g l N} x) (hy : X.Over {N | AuxNs6004 g l N} y)
include hj hN hN' hx hy
theorem aux_lem_6169 (h : aux_sym_7087 (x ⊞₂ X.ζ (N ⊔ aux_decl_292 (aux_sym_1256.aux_sym_53 g l) j)) (y ⊞₂ X.ζ (N ⊔ aux_decl_292 (aux_sym_1256.aux_sym_53 g l) j)) c) :
    aux_sym_7087 (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, aux_sym_6360, n, -, add⟩ := aux_le_lem_2912 X g l hj
  rw [← aux_iff_lem_240 aux_sym_6360, (add hN hN' hx).2, (add hN hN' hy).2] at h
  exact (aux_iff_lem_240 aux_sym_6360).1 (h.aux_lem_114 n.aux_sym_2786 (add hN hN' hx).1 (add hN hN' hy).1)
theorem aux_lem_16088 (hφ : X.AuxNs5588 {N | AuxNs6004 g l N} φ)
    (h : AuxNs4561 φ (x ⊞₂ X.ζ (N ⊔ aux_decl_292 (aux_sym_1256.aux_sym_53 g l) j)) (y ⊞₂ X.ζ (N ⊔ aux_decl_292 (aux_sym_1256.aux_sym_53 g l) j)) c) :
    AuxNs4561 φ (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, aux_sym_6360, n, off, add⟩ := aux_le_lem_2912 X g l hj
  rw [← aux_iff_lem_553 aux_sym_6360, (add hN hN' hx).2, (add hN hN' hy).2] at h
  exact (aux_iff_lem_553 aux_sym_6360).1
    (h.aux_lem_114 n.aux_sym_2786 (add hN hN' hx).1 (add hN hN' hy).1 (AuxNs5727.aux_iff_lem_554.1 (hφ M Φ aux_sym_6360 n off)).2)
end aux_sym_4644
theorem of_finset_i_sup_lem (g : aux_sym_2902 p m) (s : Finset ℕ) {j : ℕ → ℕ} (hj : ∀ l ∈ s, j l ≤ m + 1)
    (hx : ∀ l ∈ s, X.Over {N | AuxNs6004 g l N} x) (hy : ∀ l ∈ s, X.Over {N | AuxNs6004 g l N} y)
    (h : aux_sym_7087 (x ⊞₂ X.ζ (⨆ l ∈ s, aux_decl_292 (aux_sym_1256.aux_sym_53 g l) (j l))) (y ⊞₂ X.ζ (⨆ l ∈ s, aux_decl_292 (aux_sym_1256.aux_sym_53 g l) (j l))) c) :
    aux_sym_7087 x y c := by
  induction s using Finset.induction_on with
  | empty => simpa [X.aux_sym_8186.bot] using h
  | insert l s hl ih =>
    have mem := Finset.mem_insert_self l s
    rw [Finset.iSup_insert, sup_comm] at h
    refine ih (fun a ha => hj a (Finset.mem_insert_of_mem ha)) (fun a ha => hx a (Finset.mem_insert_of_mem ha))
      (fun a ha => hy a (Finset.mem_insert_of_mem ha)) (aux_lem_6169 (hj l mem) ?_ ?_ (hx l mem) (hy l mem) h)
    · exact Submodule.fg_biSup _ _ fun a _ => aux_lem_21026 _ _
    · exact iSup₂_le fun a ha => (SubmoduleLinearMapNs7.aux_le_lem_8723 _ _).trans (SubmoduleLinearMapNs7.aux_le_lem_1322 g fun e => hl (e ▸ ha))

variable (X) in
def AuxNs4544 (k : ℕ →₀ ℤ) (B : aux_sym_10453 p m) : Prop := AuxNs3780 (X.aux_decl_439 k) p fun _ (_ : Unit) => X.ζ B
namespace AuxNs4544
variable {k k' : ℕ →₀ ℤ} {B B' : aux_sym_10453 p m}
theorem aux_lem_2017 (h : AuxNs3625 B) (e : AuxNs5223 k B) : X.AuxNs4544 k B := AuxNs3780.aux_lem_19617 fun _ _ => X.aux_lem_28082 h e
theorem add (h : X.AuxNs4544 k B) (h' : X.AuxNs4544 k' B) : X.AuxNs4544 (k + k') B := aux_lem_9764 h h'
theorem aux_lem_287 (e : ℕ) (h : X.AuxNs4544 ((p ^ e : ℤ) • k) B) : X.AuxNs4544 k B := aux_lem_3572 e h
theorem map {g : aux_sym_2902 p m} (hg : AuxNs1569 g k k') (hB : AuxNs3625 B) (h : X.AuxNs4544 k B) : X.AuxNs4544 k' (aux_sym_192 g B) := by
  have aux_sym_864 := X.aux_lem_2104 (g := g) h
  simp only [X.aux_eq_lem_11588 hg, X.aux_eq_lem_3935 g hB] at aux_sym_864
  exact aux_sym_864
theorem aux_decl_213 (hB : AuxNs3625 B) (hB' : AuxNs3625 B') (d : Disjoint B B') (h : X.AuxNs4544 k B) (h' : X.AuxNs4544 k B') :
    X.AuxNs4544 k (B ⊔ B') := by
  rw [AuxNs4544, X.aux_eq_lem_8038 hB hB' d]
  exact AuxNs3780.box h h'
private theorem swap {A : aux_sym_10453 p m} (n : AuxNs5727 Ω) (hn : n.up = X.ζ A) (hA : AuxNs3625 A) (hB : AuxNs3625 B) (hB' : AuxNs3625 B')
    (sup : B' ⊔ A = B ⊔ A) (inf : B' ⊓ A = B ⊓ A) (aux_sym_10934 : n.AuxNs5301 (X.ζ B')) (up : (X.aux_decl_439 k).AuxNs5301 n.up)
    (aux_sym_1126 : n.AuxNs5301 (X.aux_decl_439 k).up ∧ n.AuxNs5301 (X.aux_decl_439 k).aux_sym_9054) (h : X.AuxNs4544 k B) : X.AuxNs4544 k B' := by
  obtain ⟨c, hc⟩ := AuxNs3780.box h (AuxNs3780.aux_lem_19617 fun _ _ => up)
  have aux_sym_2765 : X.ζ B ⊞₂ n.up = X.ζ B' ⊞₂ n.up := by rw [hn, X.aux_sym_8186.mod _ _ hB hA, X.aux_sym_8186.mod _ _ hB' hA, sup, inf]
  exact ⟨c, hc.mono fun D hD i => AuxNs5727.aux_sym_122.aux_lem_114 aux_sym_10934 aux_sym_1126.1 aux_sym_1126.2 (aux_sym_2765 ▸ hD i)⟩
private theorem aux_lem_7676 {a : ℕ} (hB : B.FG) (off : B ≤ hyp 1 a) (line : B' ≤ aux_sym_251 (aux_sym_253 a)) (h : X.AuxNs4544 k (B ⊔ B')) :
    X.AuxNs4544 (k.erase a) B := by
  obtain ⟨j, hj, rfl⟩ := SubmoduleLinearMapNs7.aux_le_lem_9435 line
  have erase : k.erase a = k + Finsupp.single a (-k a) := by
    rw [Finsupp.single_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  obtain ⟨c, hc⟩ := h.add (aux_lem_2017 (.inl (hB.sup (aux_lem_21026 _ _))) (SubmoduleLinearMapNs7.finsupp_lem_19 off line (-k a)))
  rw [← erase] at hc
  have aux_sym_1635 := aux_lem_21020 (X := X) (𝒩 := {N | AuxNs6004 1 a N}) (k := k.erase a) fun l hl =>
    SubmoduleLinearMapNs7.aux_lem_14172 fun e => hl (e ▸ Finsupp.erase_same)
  refine ⟨c, hc.mono fun D hD i f hf aux_sym_5201 => ?_⟩
  have h_step_51741 := aux_lem_16088 (g := 1) hj hB off .aux_sym_256 .aux_sym_256 (.aux_sym_262 aux_sym_1635.1 aux_sym_1635.2 f)
    (by rw [aux_sym_3680]; exact hD i f hf aux_sym_5201)
  simpa only [aux_sym_3680] using h_step_51741
theorem proj (hB : B.FG) (a : ℕ) (h : X.AuxNs4544 k B) : X.AuxNs4544 (k.erase a) (B.map (aux_sym_3763 a)) := by
  have line : (aux_sym_251 (aux_sym_253 a) : aux_sym_10453 p m).FG := Submodule.fg_span_singleton _
  have fg : ((B ⊔ aux_sym_251 (aux_sym_253 a)) ⊓ hyp 1 a).FG := aux_lem_31501 (hB.sup line) inf_le_left
  have adm : AuxNs3625 ((B ⊔ aux_sym_251 (aux_sym_253 a)) ⊓ hyp 1 a ⊔ B ⊓ aux_sym_251 (aux_sym_253 a)) := .inl (fg.sup (aux_lem_31501 hB inf_le_left))
  rw [SubmoduleLinearMapNs7.aux_eq_lem_14119]
  refine aux_lem_7676 fg inf_le_right (B' := B ⊓ aux_sym_251 (aux_sym_253 a)) inf_le_right ?_
  exact swap (X.aux_sym_1545 a) (X.aux_eq_lem_13061 a) (.inl line) (.inl hB) adm (SubmoduleLinearMapNs7.aux_eq_lem_13667 (SubmoduleLinearMapNs7.aux_lem_27577 a) B)
    (SubmoduleLinearMapNs7.aux_eq_lem_13236 (SubmoduleLinearMapNs7.aux_lem_27577 a) B) (X.aux_lem_28082 adm (SubmoduleLinearMapNs7.finsupp_lem_19 inf_le_right inf_le_right 1))
    (X.aux_lem_31164 k _).1 (X.aux_lem_31164 _ k) h
theorem aux_decl_208 (hB : B.FG) (a : ℕ) (h : X.AuxNs4544 k B) : X.AuxNs4544 (k.erase a) (B ⊓ hyp 1 a) := by
  have fg : (B ⊓ hyp 1 a).FG := aux_lem_31501 hB inf_le_left
  have adm : AuxNs3625 (B ⊓ hyp 1 a ⊔ (B ⊔ hyp 1 a) ⊓ aux_sym_251 (aux_sym_253 a)) :=
    .inl (fg.sup (aux_lem_31501 (Submodule.fg_span_singleton _) inf_le_right))
  refine aux_lem_7676 fg inf_le_right (B' := (B ⊔ hyp 1 a) ⊓ aux_sym_251 (aux_sym_253 a)) inf_le_right ?_
  refine swap (X.aux_sym_1545 a).aux_sym_191 (X.aux_eq_lem_3632 a) (.inr (aux_lem_33376 1 a)) (.inl hB) adm ?_ ?_
    (X.aux_lem_28082 adm (SubmoduleLinearMapNs7.finsupp_lem_19 inf_le_right inf_le_right 1)).symm (X.aux_lem_31164 k _).2
    ⟨(X.aux_lem_31164 _ k).1.symm, (X.aux_lem_31164 _ k).2.symm⟩ h
  · rw [sup_comm (B ⊓ hyp 1 a)]
    exact SubmoduleLinearMapNs7.aux_eq_lem_13667 (SubmoduleLinearMapNs7.aux_lem_27577 a).symm B
  · rw [sup_comm (B ⊓ hyp 1 a)]
    exact SubmoduleLinearMapNs7.aux_eq_lem_13236 (SubmoduleLinearMapNs7.aux_lem_27577 a).symm B
theorem aux_sym_425 (h : X.AuxNs4544 k B) (ι : Type) : AuxNs3780 (X.aux_decl_439 k) p fun _ (_ : ι) => X.ζ B := h.comp fun _ _ => ()
end AuxNs4544
end AuxNs2134

end aux_sym_4249.AuxNs4096
