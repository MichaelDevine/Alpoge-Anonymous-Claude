import Proofs.WittVector.MeasureWittMatrix5
import Proofs.Matrix.MatrixSubmoduleZmodEq3
import Proofs.WittVector.WittSubmoduleLinearMapEq2
import Proofs.Submodule.SubmoduleLinearMapZmod11
import Proofs.Matrix.MatrixZmodPrime33

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs1880
open aux_sym_1256

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ}
  {lam : ℝ≥0}

omit [NeZero p] in
theorem aux_lem_7899 (ok : AuxNs149 p (aux_sym_9676 U) lam) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) :
    AuxNs3846 (S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 l : aux_sym_7019 p m))) ∧
      AuxNs6681 {aux_sym_6593 p m ι l} (S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 l : aux_sym_7019 p m))) := by
  have e : aux_sym_251 (aux_sym_253 l : aux_sym_7019 p m) = AuxNs4096.aux_decl_292 (aux_sym_253 l) (m + 1) := by simp [aux_sym_251, AuxNs4096.aux_decl_292]
  have aux_sym_2841 := S.aux_sym_10068 ok.pf (le_refl (m + 1))
  rw [e, S.aux_eq_lem_9022 (aux_lem_21026 _ _), S.aux_eq_lem_15536 ok.pf aux_lem_29658 le_rfl]
  exact ⟨aux_sym_2841.aux_sym_3123 _ aux_lem_19671,
    (aux_sym_2841.eqv.aux_sym_35 (aux_lem_19671 (ι := ι) (l := l))).aux_sym_7447
        (of_finset_lem_47 (Finset.mem_singleton_self _))⟩

theorem aux_lem_763 (hU : IsOpen U) (hI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (m : ℕ) (ι : ℕ ↪ ℕ)
    (l : ℕ) : AuxNs3846 (S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) l)) ∧
      AuxNs6681 {aux_sym_6593 p m ι l} (S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) l)) :=
  ⟨(S.aux_exists_lem_338 ok (.inr (aux_lem_33376 1 l))).1, (aux_sym_948 p W D S U lam m ι l hU hI ok).2⟩

omit [NeZero p] in
theorem of_finset_lem_360 {I I' : Finset aux_sym_247} (hd : Disjoint I I') (N : AuxNs5727 W.M)
    (hu : AuxNs6681 I N.up)
    (hd' : AuxNs6681 I N.aux_sym_9054) {z : W.M.F} (hz : AuxNs3846 z) (on : AuxNs6681 I' z) :
        aux_sym_6440.AuxNs5301 N.up N.aux_sym_9054 z := by
  rw [N.aux_sym_2786.aux_sym_6701, eq_zero_of_finset_lem_24 hd.symm hz on hu, eq_zero_of_finset_lem_24 hd.symm hz on hd', add_zero]

end AuxNs1880

open aux_sym_1256 AuxNs1880 in
theorem aux_lem_27668 : AuxNs1880 := by
  intro p _ _ W _ D S U lam m hU hI ok o _ ι N N' hu hd hu' hd'
  have ne : Disjoint ({aux_sym_6593 p m ι 1} : Finset aux_sym_247) {aux_sym_6593 p o ι 0} := by
    refine Finset.disjoint_singleton.2 fun e => ?_
    have := ι.injective (congrArg Prod.snd e)
    exact one_ne_zero this
  have bu := aux_lem_7899 S ok m ι 1
  have aux_sym_2926 := aux_lem_763 S hU hI ok m ι 1
  have h_step_13529 := aux_lem_7899 S ok o ι 0
  have aux_sym_6964 := aux_lem_763 S hU hI ok o ι 0
  rw [← hu, ← hd] at *
  rw [← hu', ← hd'] at *
  refine ⟨fun b => ?_, fun i j => ?_⟩
  · cases b
    exacts [N'.aux_sym_2786, N.aux_sym_2786]
  · cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨N'.aux_sym_2786.aux_sym_5519, N'.aux_sym_2786.aux_lem_6816⟩
    · exact ⟨of_finset_lem_360 ne.symm N' h_step_13529.2 aux_sym_6964.2 bu.1 bu.2,
          of_finset_lem_360 ne.symm N' h_step_13529.2 aux_sym_6964.2 aux_sym_2926.1 aux_sym_2926.2⟩
    · exact ⟨of_finset_lem_360 ne N bu.2 aux_sym_2926.2 h_step_13529.1 h_step_13529.2,
          of_finset_lem_360 ne N bu.2 aux_sym_2926.2 aux_sym_6964.1 aux_sym_6964.2⟩
    · exact ⟨N.aux_sym_2786.aux_sym_5519, N.aux_sym_2786.aux_lem_6816⟩

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

open aux_sym_1256 MeasureSubmoduleNs3 aux_sym_7945 in
theorem aux_lem_21886 : zmodDef_115 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c aux_sym_10208 N N' _ h_step_23599 hunif h_step_3933 h_step_3918 h_step_24539 h_step_29155
  have hγ := ok.pf
  have hγ' : aux_sym_8188 p (lam • nnrealIndicatorDef_3 p - aux_sym_9676 U) := (aux_lem_31020.smul lam).aux_sym_60 hγ.1.1
  have hj : o + 1 ≤ m + 1 := ho
  set V := aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)
  set E := aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)
  set I₀ := finsetDef_354 (p ^ (o + 1)) ι {0}
  set I₁ := finsetDef_354 (p ^ (m + 1)) ι {1}
  have hd : Disjoint I₀ I₁ := by
    rw [Finset.disjoint_left]
    intro a h₁ h₂
    simp only [I₀, I₁, Finset.image_singleton, Finset.mem_singleton] at h₁ h₂
    rw [h₁, aux_sym_225, aux_sym_225] at h₂
    exact absurd (ι.injective (Prod.ext_iff.1 h₂).2) (by decide)
  have aux_sym_3480 : DependsOn V (I₀ : Set aux_sym_247) := of_zmod_finset_lem_24 ι Finsupp.support_single_subset
  have aux_sym_6275 : DependsOn E (I₁ : Set aux_sym_247) := of_zmod_finset_lem_24 ι Finsupp.support_single_subset
  have hV : AuxNs2909 V := aux_lem_19671 0
  have hE : AuxNs2909 E := aux_lem_19671 1
  have h_step_9396 : Indep V E := of_finset_lem_76 aux_sym_3480 aux_sym_6275 hd
  have aux_sym_2184 : N'.up = S.G (aux_sym_9676 U) (o + 1) (o + 1) V := by
    rw [h_step_24539, S.aux_eq_lem_9022 (Submodule.fg_span_singleton _), ← aux_eq_lem_2083,
      S.aux_eq_lem_15536 hγ (show auxDef_11798 (aux_sym_253 0 : aux_sym_7019 p o) from aux_lem_20529 1 0) le_rfl]
  have aux_sym_5895 : N.up = S.G (aux_sym_9676 U) (m + 1) (m + 1) E := by
    rw [h_step_3933, S.aux_eq_lem_9022 (Submodule.fg_span_singleton _), ← aux_eq_lem_2083,
      S.aux_eq_lem_15536 hγ (show auxDef_11798 (aux_sym_253 1 : aux_sym_7019 p m) from aux_lem_20529 1 1) le_rfl]
  have h_step_39871 : N'.aux_sym_9054 = S.co (aux_sym_9676 U) lam (o + 1) V ⊞₂ lam • finsetDef_215 W I₀ :=
    h_step_29155.trans (aux_sym_948 p W Dg S U lam o ι 0 hU hI ok).1
  have h_step_42625 : N.aux_sym_9054 = S.co (aux_sym_9676 U) lam (m + 1) E ⊞₂ lam • finsetDef_215 W I₁ :=
    h_step_3918.trans (aux_sym_948 p W Dg S U lam m ι 1 hU hI ok).1
  have aux_sym_3048 := aux_lem_6079 S hγ hV lam
  have aux_sym_9789 := aux_lem_6079 S hγ hE lam
  have h_step_43406 := aux_lem_6546 S hγ hV
  have aux_sym_3303 := aux_lem_6546 S hγ hE
  have aux_sym_9054 : N'.aux_sym_9054 ⊞₂ N.aux_sym_9054 =
      (S.co (aux_sym_9676 U) lam (o + 1) V ⊞₂ S.co (aux_sym_9676 U) lam (m + 1) E) ⊞₂ lam • finsetDef_215 W (I₀ ∪ I₁) := by
    rw [h_step_39871, h_step_42625, DistNnrealNs3.eq_of_nnreal_lem_346 hd (aux_sym_3048.2.aux_sym_7447 aux_sym_3480) (aux_sym_9789.2.aux_sym_7447 aux_sym_6275)]
  have top : (S.G (aux_sym_9676 U) (o + 1) (o + 1) V ⊞₂ S.G (aux_sym_9676 U) (m + 1) (m + 1) E) ⊞₂
      (S.co (aux_sym_9676 U) lam (o + 1) V ⊞₂ S.co (aux_sym_9676 U) lam (m + 1) E) = lam • aux_sym_9505 W (aux_sym_9859 (I₀ ∪ I₁)) := by
    have h_step_35854 := of_zmod_lem_14 S hγ ok.le hV
    rw [(dist_eq_lem_155 h_step_9396 h_step_43406.1 aux_sym_3048.1 h_step_35854.box h_step_43406.2 aux_sym_3048.2 aux_sym_3303.2 aux_sym_9789.2).2.2, S.aux_eq_lem_2323 hγ ok.le hV,
      S.aux_eq_lem_2323 hγ ok.le hE, ← aux_sym_7451, aux_eq_lem_5390, aux_eq_lem_5390, ← aux_eq_lem_4383 hd]
  have h_step_25909 : AuxNs2909 (aux_sym_352 aux_sym_10208 E) := by
    have e : zmodDef_166 aux_sym_10208 E 0 false = aux_sym_10208 := funext fun ω => by simp [zmodDef_166]
    have := aux_sym_7945.aux_lem_21941 hunif (a := false) (b := true) (by decide)
    rwa [e] at this
  set κ : ZMod (p ^ (m + 1)) := (p : ZMod (p ^ (m + 1))) ^ c
  set Y : aux_sym_1797 → ZMod (p ^ (m + 1)) := fun ω => aux_sym_10208 ω + κ * E ω
  set h_step_29582 : aux_sym_1797 → ZMod (p ^ (o + 1)) := fun ω => aux_sym_27 p (o + 1) (Y ω)
  have hYE : AuxNs2909 (aux_sym_352 Y E) := AuxNs4970.of_zmod_lem_22 h_step_25909 κ
  have hY : AuxNs2909 Y := (aux_sym_3104.1 hYE).1
  have h_step_21084 : AuxNs2909 h_step_29582 := AuxNs4037.aux_lem_6633 hj hY
  have split : ∀ ω, h_step_29582 ω = V ω + aux_sym_27 p (o + 1) κ * aux_sym_27 p (o + 1) (E ω) := fun ω => by
    simp only [h_step_29582, Y]
    rw [aux_sym_3771 hj, aux_sym_6601 hj, ← congrFun h_step_23599 ω]
  have h_step_16538 : Indep h_step_29582 E :=
    (aux_sym_3104.1 hYE).2.2.mono (fun ω ω' e => congrArg (aux_sym_27 p (o + 1)) e) fun _ _ e => e
  have h_step_1408 : S.G (aux_sym_9676 U) (o + 1) (o + 1) h_step_29582 = S.G (aux_sym_9676 U) (m + 1) (o + 1) Y := by
    rw [S.eq_of_nnreal_lem_527]
    rfl
  have low : ∀ γ, S.G γ (m + 1) (o + 1) aux_sym_10208 = S.G γ (o + 1) (o + 1) V := fun γ => by
    rw [← S.aux_eq_lem_2411 le_rfl hj]
    exact congrArg _ h_step_23599
  have aux_sym_4519 : ∀ γ, aux_sym_8188 p γ → S.G γ (o + 1) (o + 1) V ⊞₂ S.G γ (m + 1) (m + 1) E =
      S.G γ (m + 1) (o + 1) Y ⊞₂ S.G γ (m + 1) (m + 1) E := fun γ h_step_41139 => by
    have sh := S.zmod_lem_141 h_step_41139 hj le_rfl (by omega : o + 1 ≤ m + 1 + c) 1 aux_sym_10208 E h_step_25909
    simp only [mul_one] at sh
    rw [← low γ]
    exact sh.symm
  have h_step_53788 : ∀ n (Z : aux_sym_1797 → ZMod (p ^ n)),
      S.co (aux_sym_9676 U) lam n Z = S.G (lam • nnrealIndicatorDef_3 p - aux_sym_9676 U) n n Z ⊞₂ lam • aux_sym_5108 Dg n Z := fun n Z => by
    rw [S.eq_of_nnreal_lem_527]
    rfl
  have h_step_51795 : AuxNs3846 (lam • aux_sym_5108 Dg (o + 1) V) ∧ aux_sym_34 V (lam • aux_sym_5108 Dg (o + 1) V) :=
    ⟨((aux_sym_10109.aux_lem_27304 (D := Dg) _).aux_sym_3123 _ hV).smul lam,
        (aux_lem_5172 _).1.smul lam _ ((aux_sym_10109.aux_lem_27304 (D := Dg) _).eqv.aux_sym_35 hV)⟩
  have aux_sym_3392 : AuxNs3846 (lam • aux_sym_5108 Dg (m + 1) E) ∧ aux_sym_34 E (lam • aux_sym_5108 Dg (m + 1) E) :=
    ⟨((aux_sym_10109.aux_lem_27304 (D := Dg) _).aux_sym_3123 _ hE).smul lam,
        (aux_lem_5172 _).1.smul lam _ ((aux_sym_10109.aux_lem_27304 (D := Dg) _).eqv.aux_sym_35 hE)⟩
  have h_step_3061 := aux_lem_6546 S hγ' hV
  have h_step_11105 := aux_lem_6546 S hγ' hE
  have aux_sym_2044 : S.co (aux_sym_9676 U) lam (o + 1) V ⊞₂ S.co (aux_sym_9676 U) lam (m + 1) E =
      (S.G (lam • nnrealIndicatorDef_3 p - aux_sym_9676 U) (o + 1) (o + 1) V ⊞₂ S.G (lam • nnrealIndicatorDef_3 p - aux_sym_9676 U) (m + 1)
          (m + 1) E) ⊞₂
        (lam • aux_sym_5108 Dg (o + 1) V ⊞₂ lam • aux_sym_5108 Dg (m + 1) E) := by
    rw [h_step_53788, h_step_53788, (dist_eq_lem_155 h_step_9396 h_step_3061.1 h_step_51795.1 (h_step_53788 _ V ▸ aux_sym_3048.1) h_step_3061.2 h_step_51795.2 h_step_11105.2 aux_sym_3392.2).2.2]
  have h_step_44930 : (I₀ : Set aux_sym_247) ⊆ (I₀ ∪ I₁ : Finset aux_sym_247) :=
      Finset.coe_subset.2 Finset.subset_union_left
  have h_step_35363 : (I₁ : Set aux_sym_247) ⊆ (I₀ ∪ I₁ : Finset aux_sym_247) :=
      Finset.coe_subset.2 Finset.subset_union_right
  have hx : AuxNs6681 (I₀ ∪ I₁) (S.G (aux_sym_9676 U) (o + 1) (o + 1) V ⊞₂ S.G (aux_sym_9676 U) (m + 1) (m + 1) E) :=
    (of_finset_lem_31 _).1.box _ (h_step_43406.2.aux_sym_7447 (aux_sym_3480.mono h_step_44930)) _ (aux_sym_3303.2.aux_sym_7447 (aux_sym_6275.mono h_step_35363))
  have hxc : AuxNs3846 (S.co (aux_sym_9676 U) lam (o + 1) V ⊞₂ S.co (aux_sym_9676 U) lam (m + 1) E) ∧
      AuxNs6681 (I₀ ∪ I₁) (S.co (aux_sym_9676 U) lam (o + 1) V ⊞₂ S.co (aux_sym_9676 U) lam (m + 1) E) :=
    ⟨AuxNs148.aux_lem_26905 (S.of_nnreal_lem_488 hγ lam (o + 1)) (S.of_nnreal_lem_488 hγ lam (m + 1))
        (aux_sym_3104.2 ⟨hV, hE, h_step_9396⟩),
      (of_finset_lem_31 _).1.box _ (aux_sym_3048.2.aux_sym_7447 (aux_sym_3480.mono h_step_44930)) _ (aux_sym_9789.2.aux_sym_7447 (aux_sym_6275.mono h_step_35363))⟩
  obtain ⟨-, -, -, aux_sym_10934⟩ := le_of_nnreal_lem_63 (B := aux_sym_788.aux_decl_51 (I₀ ∪ I₁)) ⟨hxc.1, iff_of_finset_lem_63.2 hxc.2⟩
      (iff_of_finset_lem_63.2 hx)
    (by rw [eq_of_finset_lem_440]; exact top)
  rw [aux_sym_2184, aux_sym_5895, aux_sym_9054, ← eq_of_finset_lem_362]
  have h_step_17662 := (aux_lem_6546 S hγ h_step_21084).2
  refine aux_sym_10934 _ (iff_of_finset_lem_63.2 (h_step_17662.aux_sym_7447 fun ω ω' h => ?_)) ?_
  · rw [split, split, aux_sym_3480 fun n hn => h n (h_step_44930 hn), aux_sym_6275 fun n hn => h n (h_step_35363 hn)]
  have mass : aux_sym_10020.aux_sym_6129 (S.G (aux_sym_9676 U) (o + 1) (o + 1) h_step_29582) (aux_sym_9505 W (aux_sym_9859 (I₀ ∪ I₁))) =
      ((o + 1 : ℕ) : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 U) := by
    have aux_sym_10544 : aux_sym_9505 W V = aux_sym_9505 W (aux_sym_9859 I₀) := aux_eq_lem_5390 0
    have aux_sym_801 : aux_sym_9505 W E = aux_sym_9505 W (aux_sym_9859 I₁) := aux_eq_lem_5390 1
    have e : aux_sym_9505 W (aux_sym_9859 (I₀ ∪ I₁)) = aux_sym_9505 W (aux_sym_352 h_step_29582 E) := by
      rw [aux_eq_lem_4383 hd, ← aux_sym_10544, ← aux_sym_801, ← (aux_sym_9780 h_step_9396).1]
      refine aux_eq_lem_12077 (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        have h₁ := split ω
        have h₂ := split ω'
        rw [show h_step_29582 ω = h_step_29582 ω' from e₁, show E ω = E ω' from e₂] at h₁
        exact add_right_cancel (h₁.symm.trans h₂)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        show h_step_29582 ω = h_step_29582 ω'
        rw [split, split, show V ω = V ω' from e₁, show E ω = E ω' from e₂]
    rw [e, (aux_eq_zero_lem_205 h_step_16538 h_step_17662).1, aux_sym_876, S.aux_sym_3703 hγ le_rfl h_step_21084]
  rw [eq_of_finset_lem_440, mass, h_step_1408, aux_sym_4519 _ hγ, aux_sym_2044, aux_sym_4519 _ hγ']
  have pos : ∀ u, AuxNs3134 u → 0 ≤ aux_sym_10020.aux_sym_6129 (S.G (aux_sym_9676 U) (m + 1) (o + 1) Y) u := fun u hu =>
    aux_le_lem_4315 (S.aux_sym_10068 hγ hj) (S.aux_sym_5971 hγ hγ le_rfl le_rfl hj) hY hu
  have n₁ := pos _ ⟨I₁, aux_sym_3303.2.mono (aux_lem_31701 aux_sym_6275)⟩
  have n₂ := pos _ ⟨I₁, h_step_11105.2.mono (aux_lem_31701 aux_sym_6275)⟩
  have n₃ := pos _ ⟨I₀ ∪ I₁, (aux_lem_5172 _).1.box _ (h_step_51795.2.mono (aux_lem_31701 (aux_sym_3480.mono h_step_44930))) _
    (aux_sym_3392.2.mono (aux_lem_31701 (aux_sym_6275.mono h_step_35363)))⟩
  have b₁ := aux_lem_27896 (S.G (aux_sym_9676 U) (m + 1) (o + 1) Y) (S.G (aux_sym_9676 U) (m + 1) (o + 1) Y)
    (S.G (aux_sym_9676 U) (m + 1) (m + 1) E)
  have b₂ := aux_lem_27896 (S.G (aux_sym_9676 U) (m + 1) (o + 1) Y)
    (S.G (lam • nnrealIndicatorDef_3 p - aux_sym_9676 U) (m + 1) (o + 1) Y ⊞₂ S.G (lam • nnrealIndicatorDef_3 p - aux_sym_9676 U) (m + 1) (m + 1) E)
    (lam • aux_sym_5108 Dg (o + 1) V ⊞₂ lam • aux_sym_5108 Dg (m + 1) E)
  have b₃ := aux_lem_27896 (S.G (aux_sym_9676 U) (m + 1) (o + 1) Y) (S.G (lam • nnrealIndicatorDef_3 p - aux_sym_9676 U) (m + 1) (o + 1) Y)
    (S.G (lam • nnrealIndicatorDef_3 p - aux_sym_9676 U) (m + 1) (m + 1) E)
  have g₁ := S.gram (aux_sym_9676 U) (aux_sym_9676 U) (m + 1) (o + 1) (o + 1) Y hγ hγ hj hj hY
  have g₂ := S.gram (aux_sym_9676 U) (lam • nnrealIndicatorDef_3 p - aux_sym_9676 U) (m + 1) (o + 1) (o + 1) Y hγ hγ' hj hj hY
  rw [min_self] at g₁ g₂
  have key : (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 U)) =
      ((o + 1 : ℕ) : ℝ) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) + ((o + 1 : ℕ) : ℝ) * integralPrimeNnrealDef p (aux_sym_9676 U)
          (lam • nnrealIndicatorDef_3 p - aux_sym_9676 U) := by
    rw [← mul_add, aux_eq_lem_11541 hγ ok.le]
    ring
  change (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 U)) ≤ _
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs2709
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem aux_lem_17748 (ok : AuxNs149 p (aux_sym_9676 U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (g : aux_sym_1256.auxDef_4947) {a : aux_sym_7019 p m}
    (ha : auxDef_11798 a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 a i) = S.G (aux_sym_9676 U) (m + 1) i (aux_sym_1256.aux_decl_574 g (aux_sym_4243 ι a)) := by
  rw [S.aux_eq_lem_9022 (aux_lem_21026 a i), S.aux_eq_lem_15536 ok.pf ha hi, (S.aux_sym_10068 ok.pf hi).eqv g _ (aux_lem_10788 ha)]

theorem eventually_filter_exists_lem_6 (hU : IsOpen U) (hI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) {o : ℕ} (ι : ℕ ↪ ℕ)
    {a : aux_sym_7019 p o}
    (ha : a 0 = 1) (N' : AuxNs5727 W.M) (hu : N'.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p o)))
    (hd : N'.aux_sym_9054 = S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p o) 0)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, N'.aux_sym_122 p D c (S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 a)) := by
  obtain ⟨Ω, X, φ, hφ, e⟩ := S.aux_eq_lem_5389 hU hI ok o ι
  have hN : N' = (X.aux_sym_1545 0).map hφ := AuxNs5727.ext
    (by rw [hu, ← e _ (.inl (Submodule.fg_span_singleton _)), ← X.aux_eq_lem_13061]; rfl)
    (by rw [hd, ← e _ (.inr (aux_lem_33376 _ _)), ← X.aux_eq_lem_3632]; rfl)
  obtain ⟨c, hc⟩ := X.finsupp_lem_46 ha
  refine ⟨c, hc.mono fun D hD => ?_⟩
  rw [hN, ← e _ (.inl (Submodule.fg_span_singleton _))]
  exact (AuxNs5727.aux_sym_122.aux_iff_lem_23 hφ).2 (hD ())

end AuxNs2709

open AuxNs2709 in
theorem aux_lem_16982 : AuxNs2709 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c aux_sym_10208 N' _ h_step_23599 _ h_step_24539 h_step_29155
  have hle : o + 1 ≤ m + 1 := ho
  set I := ({aux_sym_6593 p o ι 1, aux_sym_6593 p m ι 1} : Finset _)
  have h_step_42896 : aux_sym_1256.AuxNs2909 fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m) ω) := by
    have := (aux_lem_19671 (ι := ι) (l := 1) (m := m)).comp
      (aux_sym_1256.aux_lem_30302 (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (o + 1)))).toAddMonoidHom
        (ZMod.castHom_surjective (pow_dvd_pow p hle)))
    simp only [aux_sym_1256.zmod_eq_lem_170 hle]
    exact this
  obtain ⟨g, hg, h_step_13826⟩ := aux_sym_1256.conj (Z := aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o))
    (Z' := fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m) ω)) (I := I)
    (of_finset_lem_47 (by simp [I]))
    (fun _ _ h => congrArg (aux_sym_1256.aux_sym_27 p (o + 1)) (of_finset_lem_47 (by simp [I]) h))
    (aux_sym_1256.aux_sym_1069.aux_lem_22646 aux_lem_19671 h_step_42896)
  have hd : Disjoint {aux_sym_6593 p o ι 0} I := Finset.disjoint_singleton_left.2 (by
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => zero_ne_one (ι.injective (congrArg Prod.snd e)),
      fun e => zero_ne_one (ι.injective (congrArg Prod.snd e))⟩)
  have h_step_53760 : aux_sym_1256.aux_decl_574 g (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) = aux_sym_4243 ι (aux_sym_253 0) :=
    AuxNs36.AuxNs4101.eq_of_finset_lem_227 hg hd (of_finset_lem_47 (Finset.mem_singleton_self _))
  set a : aux_sym_7019 p o := aux_sym_253 0 + (p : ZMod (p ^ (o + 1))) ^ c • aux_sym_253 1
  have ha : a 0 = 1 := by simp [a]
  have hy : S.G (aux_sym_9676 U) (o + 1) (o + 1) (fun ω =>
      aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω + (p : ZMod (p ^ (m + 1))) ^ c *
      aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m) ω)) = g • S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 a) := by
    rw [show aux_sym_251 a = aux_decl_292 a (o + 1) from (aux_eq_lem_2083 a).symm,
        aux_lem_17748 S ok ι g (aux_lem_21015 ha) le_rfl]
    congr 1
    funext ω
    have e0 := congrFun h_step_53760 ω
    have e1 := congrFun h_step_13826 ω
    have aux_sym_3994 := congrFun h_step_23599 ω
    simp only [aux_sym_1256.aux_decl_574, Function.comp_apply] at e0 e1 aux_sym_3994 ⊢
    simp only [a, aux_sym_4243, aux_sym_1256.aux_lem_32335, aux_sym_1256.aux_eq_lem_4425] at e0 e1 ⊢
    have hp : aux_sym_1256.aux_sym_27 p (o + 1) ((p : ZMod (p ^ (m + 1))) ^ c) =
        (p : ZMod (p ^ (o + 1))) ^ c := by
      rw [aux_sym_1256.zmod_eq_lem_170 hle, map_pow, map_natCast]
    rw [aux_sym_1256.aux_sym_3771 hle, aux_sym_1256.aux_sym_6601 hle, aux_sym_3994, e0, e1, hp]
  have up := (AuxNs36.aux_lem_31062 p W Dg S U lam o hU hI ok ι 0 (o + 1) le_rfl).2 g I hg hd
  have aux_sym_9054 := (aux_sym_948 p W Dg S U lam o ι 0 hU hI ok).2 g I hg hd
  have hfix : N'.map (W.fld_1840 g) = N' := AuxNs5727.ext (by show g • N'.up = N'.up; rw [h_step_24539]; exact up)
    (by show g • N'.aux_sym_9054 = N'.aux_sym_9054; rw [h_step_29155]; exact aux_sym_9054)
  obtain ⟨c', hc'⟩ := eventually_filter_exists_lem_6 S hU hI ok ι ha N' h_step_24539 h_step_29155
  refine ⟨c', hc'.mono fun D hD => ?_⟩
  have key := (AuxNs5727.aux_sym_122.aux_iff_lem_23 (W.fld_1840 g)).2 hD
  rw [hfix] at key
  rw [hy]
  exact key

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs3827
variable {p : ℕ} [Fact p.Prime]

theorem aux_lem_6330 [NeZero p] (y : AuxNs265 p) : AuxNs564 (matrixDef_132 y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [matrixDef_132] at this

end AuxNs3827

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end
