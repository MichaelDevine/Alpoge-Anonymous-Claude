import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafDerivationEq
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafListDefs2
import Reductions.Scheme.SchemeSheafRingHomDefs
import Reductions.Scheme.SchemeSheafComap8
import Reductions.Scheme.SchemeSheafListDefs11
import Reductions.Scheme.SchemeSheafList25
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafListEq27
import Reductions.Scheme.SchemeSheafListEq20
import Reductions.Scheme.SchemeSheafList3
import Reductions.Scheme.SchemeSheafComapEq16
import Reductions.Scheme.SchemeSheafList10
import Reductions.Scheme.SchemeSheafList55
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafRingHom15
import Reductions.Scheme.SchemeSheafSubmonoidEq
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem aux_lem_11924 (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (u : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) (i : ℕ) (hi : i ≤ u.length) :
    AlgebraicGeometry.IsNoetherian (u.obj i) := by
  have hlen : i ≤ u.auxDef_2183.length := hi.trans_eq (AuxNs3839.aux_eq_lem_10399 u).symm
  have h := AuxNs4161.aux_lem_2317 aux_lem_22218 hT u.auxDef_2183 i hlen
  rwa [AuxNs3839.aux_eq_lem_16142] at h

private theorem nonempty_of_scheme_lem_11 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (aux_sym_10493 : AlgebraicGeometry.Flat g) (h_step_31792 : AuxStruct71 X) (sU : AuxStruct71 Y)
    (hD : h_step_31792.length = 0) (hU : sU.length = 0) :
    Nonempty (AuxNs4672 g sU h_step_31792) := by
  have := aux_sym_10493
  refine ⟨AuxNs4672.auxDef_2187 (AuxNs4672.schemeDef_273 g (AuxStruct155.auxDef_8343 h_step_31792) ?_
    (AuxStruct155.auxDef_8343 sU) ?_)⟩
  · intro i hi
    rw [AuxStruct155.aux_eq_lem_3588 h_step_31792, hD] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · exact (AuxStruct155.aux_eq_lem_3588 sU).trans hU

private theorem aux_eq_zero_lem_583 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : (S : AuxNs6492.{u}) → S.dim ≤ T.dim → S.AuxNs274) :
    (auxDef_11941 hinv T rc 0).auxDef_2183.toAuxStruct71.length = 0 := by
  have h : (auxDef_11941 hinv T rc 0).length = 0 := by
    rw [aux_eq_lem_4349, eq_zero_of_scheme_sheaf_lem_2]
  exact (AuxNs3839.aux_eq_lem_10399 (auxDef_11941 hinv T rc 0)).trans h

private theorem ne_of_scheme_sheaf_lem_2 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs3839 p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (σ : AuxNs4161 (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (hm : (AuxNs3839.aux_decl_829 σ).AuxNs5738 (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length)) :
    sheafOptionDef s J μ σ ≠ none := by
  have he : sheafOptionDef s J μ σ = some ((AuxNs3839.aux_decl_829 σ).schemeSheafListDef_44
      (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) hm) := by
    unfold sheafOptionDef
    exact dif_pos hm
  rw [he]
  exact Option.some_ne_none _

private theorem comap_eq_of_scheme_sheaf_lem_70 {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ X}
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : AuxNs3839 p I m E) (s' : AuxNs3839 q I' m' E') (hm : m' = m)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (aux_sym_10493 : AlgebraicGeometry.Flat g)
    (hI : I' = I.comap g)
    (hE : AuxNs6492.AuxNs1775 E' (E.map fun D => D.comap g))
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j)) :
    s'.ideal s'.length = (s.ideal s.length).comap c.auxDef_109 ∧
      AuxNs6492.AuxNs1775 (s'.boundary s'.length)
        ((s.boundary s.length).map fun D => D.comap c.auxDef_109) := by
  subst hm
  have := aux_sym_10493
  exact AuxNs4672.comap_eq_of_scheme_sheaf_lem_119 s s' c hI hE hN hN'

private theorem aux_sym_823 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (n : ℕ) (A B : AuxNs588.{u}) (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hT' : T'.AuxNs91) (hdim : T.dim ≤ n) (h_step_302 : T'.dim ≤ n)
    (h_step_5457 : T'.mult = T.mult) (h_step_30888 : T'.ideal = T.ideal.comap g)
    (h_step_19076 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (s' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (hcont : auxDef_10548 T s) :
    (auxDef_10548 T' s' ∧ Nonempty (AuxNs4672 g
        (auxDef_12498 hinv T' (aux_sym_8185 T' A) s').auxDef_2183.toAuxStruct71
        (auxDef_12498 hinv T (aux_sym_8185 T A) s).auxDef_2183.toAuxStruct71)) ∨
      Nonempty (AuxNs4672 g s'.auxDef_2183.toAuxStruct71
        (auxDef_12498 hinv T (aux_sym_8185 T A) s).auxDef_2183.toAuxStruct71) := by
  classical
  obtain ⟨h_step_53799, h_step_49622⟩ :=
    comap_eq_of_scheme_sheaf_lem_70 s s' h_step_5457 c hbc.flat h_step_30888 h_step_19076
      (aux_lem_11924 T hT s) (aux_lem_11924 T' hT' s')
  have hle : auxDef_8301 T' s' ≤ auxDef_8301 T s :=
    le_of_comap_lem hG hinv n A T T' g hT hT' hdim h_step_302 h_step_5457 h_step_30888 h_step_19076 hbc
      s s' c h_step_53799 h_step_49622
  have hNM : sheafDef_22 T' s' = (sheafDef_22 T s).comap c.auxDef_109 :=
    comap_eq_lem_46 hG hinv n A T T' g hT hT' hdim h_step_302 h_step_5457 h_step_30888
      h_step_19076 hbc s s' c h_step_53799 h_step_49622
  have aux_sym_5952 : (sheafDef_13 T s (sheafDef_22 T s) (auxDef_8301 T s)).AuxNs91 :=
    aux_lem_18368 hG hT s hcont
  have h_step_33004 : aux_sym_2398 ((sheafDef_22 T s).comap c.auxDef_109) (auxDef_8301 T s) = ∅ →
      Nonempty (AuxNs4672 g s'.auxDef_2183.toAuxStruct71
        (auxDef_12498 hinv T (aux_sym_8185 T A) s).auxDef_2183.toAuxStruct71) := by
    intro hempty
    have hL : auxDef_12498 hinv T (aux_sym_8185 T A) s
        = sheafDef_19 hinv T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s) := rfl
    rw [hL]
    exact nonempty_of_sheaf_comap_lem hG hinv n A B hspec T T' g hT hT' hdim h_step_302
      h_step_5457 h_step_30888 h_step_19076 hbc s s' c h_step_53799 h_step_49622 (sheafDef_22 T s) (auxDef_8301 T s)
      aux_sym_5952 hempty
  by_cases hcont' : auxDef_10548 T' s'
  · by_cases heq : auxDef_8301 T' s' = auxDef_8301 T s
    · refine Or.inl ⟨hcont', ?_⟩
      refine nonempty_of_comap_lem hG hinv n A B hspec T T' g hT hT' hdim
        h_step_302 h_step_5457 h_step_30888 h_step_19076 hbc s s' c h_step_53799 h_step_49622 hcont hcont' heq ?_
      intro h h'
      refine iff_of_false ?_ ?_
      · exact ne_of_scheme_sheaf_lem_2 s (sheafDef_22 T s) (auxDef_8301 T s) _
          (aux_lem_22592 hG hspec hT hdim s hcont)
      · have h_step_39795 := aux_lem_22592 hG hspec hT' h_step_302 s' hcont'
        rw [hNM, heq] at h_step_39795
        exact ne_of_scheme_sheaf_lem_2 s' ((sheafDef_22 T s).comap c.auxDef_109) (auxDef_8301 T s) _
          h_step_39795
    · refine Or.inr (h_step_33004 ?_)
      exact comap_eq_lem_52 hG hinv n A T T' g hT hT'
        hdim h_step_302 h_step_5457 h_step_30888 h_step_19076 hbc s s' c h_step_53799 h_step_49622 (lt_of_le_of_ne hle heq)
  · refine Or.inr (h_step_33004 ?_)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact comap_eq_lem_52 hG hinv n A T T' g hT hT'
        hdim h_step_302 h_step_5457 h_step_30888 h_step_19076 hbc s s' c h_step_53799 h_step_49622 hlt
    · have h1 : T'.mult ≤ auxDef_8301 T' s' := by
        rw [h_step_5457, heq]
        exact ((aux_iff_lem_325 T s).1 hcont).1
      have h2 : ¬ (aux_sym_2398 (sheafDef_22 T' s') (auxDef_8301 T' s')).Nonempty := fun hx =>
        hcont' ((aux_iff_lem_325 T' s').2 ⟨h1, hx⟩)
      have h3 := Set.not_nonempty_iff_eq_empty.mp h2
      rw [hNM, heq] at h3
      exact h3

theorem comap_exists_lem (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (n : ℕ) (A B : AuxNs588.{u}) (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hT' : T'.AuxNs91) (hdim : T.dim ≤ n) (h_step_302 : T'.dim ≤ n)
    (h_step_5457 : T'.mult = T.mult) (h_step_30888 : T'.ideal = T.ideal.comap g)
    (h_step_19076 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535) (f : ℕ) :
    ∃ (f' : ℕ) (c : AuxNs4672 g
        (auxDef_11941 hinv T' (aux_sym_8185 T' A) f').auxDef_2183.toAuxStruct71
        (auxDef_11941 hinv T (aux_sym_8185 T A) f).auxDef_2183.toAuxStruct71),
      (auxDef_11941 hinv T' (aux_sym_8185 T' A) f').ideal
          (auxDef_11941 hinv T' (aux_sym_8185 T' A) f').length =
        ((auxDef_11941 hinv T (aux_sym_8185 T A) f).ideal
          (auxDef_11941 hinv T (aux_sym_8185 T A) f).length).comap c.auxDef_109 ∧
      AuxNs6492.AuxNs1775
        ((auxDef_11941 hinv T' (aux_sym_8185 T' A) f').boundary
          (auxDef_11941 hinv T' (aux_sym_8185 T' A) f').length)
        (((auxDef_11941 hinv T (aux_sym_8185 T A) f).boundary
          (auxDef_11941 hinv T (aux_sym_8185 T A) f).length).map fun D => D.comap c.auxDef_109) := by
  classical
  have key : ∀ j : ℕ, ∃ f' : ℕ, Nonempty (AuxNs4672 g
      (auxDef_11941 hinv T' (aux_sym_8185 T' A) f').auxDef_2183.toAuxStruct71
      (auxDef_11941 hinv T (aux_sym_8185 T A) j).auxDef_2183.toAuxStruct71) := by
    intro j
    induction j with
    | zero =>
        exact ⟨0, nonempty_of_scheme_lem_11 g hbc.flat _ _
          (aux_eq_zero_lem_583 hinv T (aux_sym_8185 T A))
          (aux_eq_zero_lem_583 hinv T' (aux_sym_8185 T' A))⟩
    | succ j ih =>
        obtain ⟨f', hc⟩ := ih
        obtain ⟨c⟩ := hc
        by_cases hcont : auxDef_10548 T (auxDef_11941 hinv T (aux_sym_8185 T A) j)
        · rcases aux_sym_823 hG hinv n A B hspec T T' g hT hT' hdim h_step_302 h_step_5457
            h_step_30888 h_step_19076 hbc (auxDef_11941 hinv T (aux_sym_8185 T A) j)
            (auxDef_11941 hinv T' (aux_sym_8185 T' A) f') c hcont with ⟨hcont', hcmp⟩ | hcmp
          · refine ⟨f' + 1, ?_⟩
            rw [aux_eq_lem_9375 hinv T (aux_sym_8185 T A) j hcont,
              aux_eq_lem_9375 hinv T' (aux_sym_8185 T' A) f' hcont']
            exact hcmp
          · refine ⟨f', ?_⟩
            rw [aux_eq_lem_9375 hinv T (aux_sym_8185 T A) j hcont]
            exact hcmp
        · refine ⟨f', ?_⟩
          rw [aux_eq_lem_1470 hinv T (aux_sym_8185 T A) j hcont]
          exact ⟨c⟩
  obtain ⟨f', hc⟩ := key f
  obtain ⟨c⟩ := hc
  refine ⟨f', c, ?_⟩
  exact comap_eq_of_scheme_sheaf_lem_70 (auxDef_11941 hinv T (aux_sym_8185 T A) f)
    (auxDef_11941 hinv T' (aux_sym_8185 T' A) f') h_step_5457 c hbc.flat h_step_30888 h_step_19076
    (aux_lem_11924 T hT (auxDef_11941 hinv T (aux_sym_8185 T A) f))
    (aux_lem_11924 T' hT' (auxDef_11941 hinv T' (aux_sym_8185 T' A) f'))

private theorem comap_eq_lem_24 (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hT' : T'.AuxNs91) (aux_sym_10493 : AlgebraicGeometry.Flat g)
    (h_step_5457 : T'.mult = T.mult) (h_step_30888 : T'.ideal = T.ideal.comap g)
    (h_step_19076 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (s' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71) :
    s'.ideal s'.length = (s.ideal s.length).comap c.auxDef_109 ∧
      AuxNs6492.AuxNs1775 (s'.boundary s'.length)
        ((s.boundary s.length).map fun D => D.comap c.auxDef_109) := by
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    have h := AuxNs4161.aux_lem_2317 aux_lem_22218 hT s.auxDef_2183 i
      (by rw [AuxNs3839.aux_eq_lem_10399]; exact hi)
    rwa [AuxNs3839.aux_eq_lem_16142] at h
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    have h := AuxNs4161.aux_lem_2317 aux_lem_22218 hT' s'.auxDef_2183 j
      (by rw [AuxNs3839.aux_eq_lem_10399]; exact hj)
    rwa [AuxNs3839.aux_eq_lem_16142] at h
  exact comap_eq_of_scheme_sheaf_lem_70 s s' h_step_5457 c aux_sym_10493 h_step_30888 h_step_19076 hN hN'

private theorem eq_of_sheaf_lem_43 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u})
    (hT : T.AuxNs91) (A : AuxNs588.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hcont : auxDef_5721 T s) (K : (s.obj s.length).IdealSheafData) (ν : ℕ)
    (hK : sheafDef_14 T s = K) (hν : T.mult * aux_sym_8295 T s = ν)
    (h : (sheafDef_13 T s K ν).dim ≤ T.dim) :
    ¬ (sheafOptionDef s K ν (aux_sym_8185 T A (sheafDef_13 T s K ν) h) = none) := by
  subst hK
  subst hν
  exact ne_of_scheme_sheaf_lem_2 s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)
    (aux_sym_8185 T A (sheafDef_13 T s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)) h)
    (aux_lem_3071 hG hT A s hcont)

private theorem nonempty_of_comap_lem_3 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (n : ℕ) (A B : AuxNs588.{u}) (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hT' : T'.AuxNs91) (hdim : T.dim ≤ n) (h_step_302 : T'.dim ≤ n)
    (h_step_5457 : T'.mult = T.mult) (h_step_30888 : T'.ideal = T.ideal.comap g)
    (h_step_19076 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535) :
    Nonempty (AuxNs4672 g
      (aux_sym_3614 hinv T' (aux_sym_8185 T' A)).auxDef_2183.toAuxStruct71
      (aux_sym_3614 hinv T (aux_sym_8185 T A)).auxDef_2183.toAuxStruct71) := by
  obtain ⟨f₁, c, hI, hB⟩ := comap_exists_lem hG hinv n A B hspec T T' g hT
    hT' hdim h_step_302 h_step_5457 h_step_30888 h_step_19076 hbc (sheafDef_11 (sheafListDef_9 T.boundary T.ideal) + 1)
  have aux_sym_8976 : auxDef_11941 hinv T (aux_sym_8185 T A)
      (sheafDef_11 (sheafListDef_9 T.boundary T.ideal) + 1) = aux_sym_3614 hinv T (aux_sym_8185 T A) :=
    (aux_lem_8344 hinv T (aux_sym_8185 T A)).symm
  have h_step_16897 : ¬ auxDef_10548 T (auxDef_11941 hinv T (aux_sym_8185 T A)
      (sheafDef_11 (sheafListDef_9 T.boundary T.ideal) + 1)) := by
    rw [aux_sym_8976]
    exact aux_lem_20640 hG hinv hspec hT hdim
  have h_step_27070 : ¬ auxDef_10548 T' (auxDef_11941 hinv T' (aux_sym_8185 T' A) f₁) := by
    intro hc
    exact h_step_16897 (of_comap_lem_4 hG hinv n A T T' g hT hT' hdim h_step_302 h_step_5457 h_step_30888
      h_step_19076 hbc
      (auxDef_11941 hinv T (aux_sym_8185 T A) (sheafDef_11 (sheafListDef_9 T.boundary T.ideal) + 1))
      (auxDef_11941 hinv T' (aux_sym_8185 T' A) f₁) c hI hB hc)
  have h1 : auxDef_11941 hinv T' (aux_sym_8185 T' A)
      (max f₁ (sheafDef_11 (sheafListDef_9 T'.boundary T'.ideal) + 1))
      = auxDef_11941 hinv T' (aux_sym_8185 T' A) f₁ :=
    aux_le_lem_4463 hinv T' (aux_sym_8185 T' A) f₁ h_step_27070
      (max f₁ (sheafDef_11 (sheafListDef_9 T'.boundary T'.ideal) + 1)) (le_max_left _ _)
  have h2 : auxDef_11941 hinv T' (aux_sym_8185 T' A)
      (max f₁ (sheafDef_11 (sheafListDef_9 T'.boundary T'.ideal) + 1))
      = aux_sym_3614 hinv T' (aux_sym_8185 T' A) :=
    aux_eq_lem_10398 hG hinv hspec hT' h_step_302
      (max f₁ (sheafDef_11 (sheafListDef_9 T'.boundary T'.ideal) + 1)) (le_max_right _ _)
  have aux_sym_10764 : auxDef_11941 hinv T' (aux_sym_8185 T' A) f₁ = aux_sym_3614 hinv T' (aux_sym_8185 T' A) :=
    h1.symm.trans h2
  refine ⟨?_⟩
  rw [← aux_sym_10764, ← aux_sym_8976]
  exact c

theorem comap_exists_lem_2 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (n : ℕ) (A B : AuxNs588.{u}) (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hT' : T'.AuxNs91) (hdim : T.dim ≤ n) (h_step_302 : T'.dim ≤ n)
    (h_step_5457 : T'.mult = T.mult) (h_step_30888 : T'.ideal = T.ideal.comap g)
    (h_step_19076 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535) (f : ℕ) :
    ∃ (f' : ℕ) (c : AuxNs4672 g
        (auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A))
          f').auxDef_2183.toAuxStruct71
        (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A))
          f).auxDef_2183.toAuxStruct71),
      (auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f').ideal
          (auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f').length =
        ((auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) f).ideal
          (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) f).length).comap
            c.auxDef_109 ∧
      AuxNs6492.AuxNs1775
        ((auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f').boundary
          (auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f').length)
        (((auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) f).boundary
          (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) f).length).map
            fun D => D.comap c.auxDef_109) := by
  have aux_sym_10493 : AlgebraicGeometry.Flat g := hbc.flat
  have key : ∀ m : ℕ, ∃ f' : ℕ, Nonempty (AuxNs4672 g
      (auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A))
        f').auxDef_2183.toAuxStruct71
      (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A))
        m).auxDef_2183.toAuxStruct71) := by
    intro m
    induction m with
    | zero =>
        exact ⟨0, nonempty_of_comap_lem_3 hG hinv n A B hspec T T' g hT hT' hdim h_step_302 h_step_5457
          h_step_30888 h_step_19076 hbc⟩
    | succ m ih =>
        obtain ⟨f₁, hc⟩ := ih
        obtain ⟨c⟩ := hc
        by_cases hcont : auxDef_5721 T
            (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m)
        · obtain ⟨hI, hB⟩ := comap_eq_lem_24 T T' g hT hT' aux_sym_10493 h_step_5457 h_step_30888 h_step_19076
            (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m)
            (auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f₁) c
          have h_step_17779 := aux_lem_18106 hinv T (aux_sym_8185 T A)
            (aux_sym_3614 hinv T (aux_sym_8185 T A)) m hcont
          have hle := le_of_comap_lem_3 hG hinv n A T T' g hT hT' hdim h_step_302 h_step_5457
            h_step_30888 h_step_19076 hbc
            (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m)
            (auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f₁) c hI hB
          rcases hle.lt_or_eq with hlt | heq
          · have aux_sym_5952 := aux_lem_32093 hG hT
              (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m) hcont
            have hempty := comap_eq_lem_33 hG hinv n A
              T T' g hT hT' hdim h_step_302 h_step_5457 h_step_30888 h_step_19076 hbc
              (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m)
              (auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f₁) c hI hB
              hlt
            refine ⟨f₁, ?_⟩
            rw [h_step_17779]
            exact nonempty_of_sheaf_comap_lem hG hinv n A B hspec T T' g hT hT'
              hdim h_step_302 h_step_5457 h_step_30888 h_step_19076 hbc
              (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m)
              (auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f₁) c hI hB
              (sheafDef_14 T
                (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m))
              (T.mult * aux_sym_8295 T
                (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m)) aux_sym_5952 hempty
          · have h_step_3469 : (1 : ℕ) ≤ aux_sym_8295 T
                (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m) := hcont
            have hcont' : auxDef_5721 T'
                (auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f₁) := by
              show (1 : ℕ) ≤ aux_sym_8295 T'
                (auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f₁)
              exact le_trans h_step_3469 heq.ge
            have h_step_16967 := comap_eq_lem_37 hG hinv n A T T' g hT hT' hdim
              h_step_302 h_step_5457 h_step_30888 h_step_19076 hbc
              (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m)
              (auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f₁) c hI hB
              heq
            have h_step_25950 : T'.mult * aux_sym_8295 T'
                (auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f₁)
                = T.mult * aux_sym_8295 T
                  (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m) := by
              rw [h_step_5457, heq]
            refine ⟨f₁ + 1, ?_⟩
            rw [h_step_17779, aux_lem_18106 hinv T' (aux_sym_8185 T' A)
              (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f₁ hcont']
            refine nonempty_of_comap_lem_2 hG hinv n A B hspec T T' g hT hT'
              hdim h_step_302 h_step_5457 h_step_30888 h_step_19076 hbc
              (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m)
              (auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f₁) c hI hB
              hcont hcont' heq ?_
            intro h h'
            refine iff_of_false ?_ ?_
            · exact eq_of_sheaf_lem_43 hG T hT A
                (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m) hcont
                (sheafDef_14 T
                  (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m))
                (T.mult * aux_sym_8295 T
                  (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m))
                rfl rfl h
            · exact eq_of_sheaf_lem_43 hG T' hT' A
                (auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f₁) hcont'
                ((sheafDef_14 T
                  (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m)).comap
                    c.auxDef_109)
                (T.mult * aux_sym_8295 T
                  (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m))
                h_step_16967 h_step_25950 h'
        · refine ⟨f₁, ?_⟩
          rw [aux_eq_lem_9774 hinv T (aux_sym_8185 T A)
            (aux_sym_3614 hinv T (aux_sym_8185 T A)) m hcont]
          exact ⟨c⟩
  obtain ⟨f', hn⟩ := key f
  obtain ⟨c⟩ := hn
  exact ⟨f', c, comap_eq_lem_24 T T' g hT hT' aux_sym_10493 h_step_5457 h_step_30888 h_step_19076
    (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) f)
    (auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f') c⟩

private theorem aux_mem_lem_2659 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (T : AuxNs6492.{u}) (hT : T.AuxNs91) (σ : T.AuxNs274)
    (j : ℕ) (hj : j ≤ σ.toAuxStruct71.length) (z : ↥(σ.toAuxStruct71.auxDef_136 j))
    (hz : z ∈ aux_sym_2398 (σ.ideal j) T.mult) :
    (σ.toAuxStruct71.aux_sym_535 j).base z ∈ aux_sym_2398 T.ideal T.mult := by
  have aux_sym_1515 : ∀ l ≤ σ.toAuxStruct71.length, (T.aux_sym_217 σ l).AuxNs91 := by
    intro l hl
    exact hG.fld_1983.fld_2573 T hT σ l hl
  have hsub := AuxNs4161.aux_subset_lem_132
    (aux_lem_12436 hG.fld_1983)
    T σ aux_sym_1515 T.mult le_rfl 0 j (Nat.zero_le j) hj
  have h0 : (σ.toAuxStruct71.aux_decl_44 (Nat.zero_le j)).base z ∈ aux_sym_2398 (σ.ideal 0) T.mult := hsub hz
  rw [σ.aux_sym_3230, hinv.aux_sym_2465 σ.toAuxStruct71.isoZero T.ideal T.mult] at h0
  have hcomp : (σ.toAuxStruct71.aux_sym_535 j).base z
      = (σ.toAuxStruct71.isoZero.hom).base ((σ.toAuxStruct71.aux_decl_44 (Nat.zero_le j)).base z) := by
    rw [AuxStruct71.aux_eq_lem_8889]
    simp
  rw [hcomp]
  exact h0

private theorem nonempty_of_scheme_lem_8 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (aux_sym_10493 : AlgebraicGeometry.Flat g) (h_step_31792 : AuxStruct71 X) (sU : AuxStruct71 Y)
    (hU : sU.length = 0)
    (h_step_55447 : ∀ i : ℕ, i < h_step_31792.length → ∀ z : ↥(h_step_31792.auxDef_136 i), z ∈ (h_step_31792.center i).support →
      ∀ y : ↥Y, g.base y ≠ (h_step_31792.aux_sym_535 i).base z) :
    Nonempty (AuxNs4672 g sU h_step_31792) := by
  have := aux_sym_10493
  refine ⟨AuxNs4672.auxDef_2187 (AuxNs4672.schemeDef_273 g (AuxStruct155.auxDef_8343 h_step_31792) ?_
    (AuxStruct155.auxDef_8343 sU) ?_)⟩
  · intro i hi z hz y
    rw [AuxStruct155.aux_eq_lem_3588 h_step_31792] at hi
    have h_step_23906 : (AuxStruct155.auxDef_8343 h_step_31792).proj i = h_step_31792.aux_sym_535 i :=
      (AuxStruct155.aux_eq_lem_9420 (AuxStruct155.auxDef_8343 h_step_31792) i).symm.trans
        (AuxStruct155.eq_of_scheme_lem_412 h_step_31792 i)
    rw [h_step_23906]
    exact h_step_55447 i hi z hz y
  · exact (AuxStruct155.aux_eq_lem_3588 sU).trans hU

private theorem comap_eq_lem_4 {T T' : AuxNs6492.{u}} (g : T'.scheme ⟶ T.scheme)
    (S₁ S₂ : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (R₁ R₂ : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hS : S₁ = S₂) (hR : R₁ = R₂)
    (hex : ∃ c : AuxNs4672 g S₁.auxDef_2183.toAuxStruct71 R₁.auxDef_2183.toAuxStruct71,
      S₁.ideal S₁.length = (R₁.ideal R₁.length).comap c.auxDef_109 ∧
      AuxNs6492.AuxNs1775 (S₁.boundary S₁.length)
        ((R₁.boundary R₁.length).map fun D => D.comap c.auxDef_109)) :
    ∃ c : AuxNs4672 g S₂.auxDef_2183.toAuxStruct71 R₂.auxDef_2183.toAuxStruct71,
      S₂.ideal S₂.length = (R₂.ideal R₂.length).comap c.auxDef_109 ∧
      AuxNs6492.AuxNs1775 (S₂.boundary S₂.length)
        ((R₂.boundary R₂.length).map fun D => D.comap c.auxDef_109) := by
  subst hS
  subst hR
  exact hex

private theorem of_sheaf_lem_32 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν)
    (h : AuxNs982.AuxNs526 (sheafDef_13 T s J μ)) :
    AuxNs982.AuxNs526 (sheafDef_13 T s K ν) := by
  subst hJK
  subst hμν
  exact h

private theorem of_sheaf_lem_40 (hinv : SchemeSheafListStruct6.{u})
    (T T' : AuxNs6492.{u})
    (S : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (S' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (f : S'.obj S'.length ⟶ S.obj S.length)
    (J : (S.obj S.length).IdealSheafData) (μ : ℕ)
    (K₁ K₂ : (S'.obj S'.length).IdealSheafData) (ν₁ ν₂ : ℕ)
    (hK : K₁ = K₂) (hν : ν₁ = ν₂)
    (h : AuxNs3978 f (auxDef_8669 hinv (sheafDef_13 T' S' K₁ ν₁)).toAuxStruct71
      (auxDef_8669 hinv (sheafDef_13 T S J μ)).toAuxStruct71) :
    AuxNs3978 f (auxDef_8669 hinv (sheafDef_13 T' S' K₂ ν₂)).toAuxStruct71
      (auxDef_8669 hinv (sheafDef_13 T S J μ)).toAuxStruct71 := by
  subst hK
  subst hν
  exact h

private theorem of_comap_lem_12 (hinv : SchemeSheafListStruct6.{u})
    (aux_sym_6613 : AuxNs4130.{u})
    (n : ℕ) (A : AuxNs588.{u}) (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535)
    (S : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (S' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g S'.auxDef_2183.toAuxStruct71 S.auxDef_2183.toAuxStruct71)
    (h_step_5457 : T'.mult = T.mult)
    (h_step_13511 : S'.ideal S'.length = (S.ideal S.length).comap c.auxDef_109)
    (h_step_18962 : AuxNs6492.AuxNs1775 (S'.boundary S'.length)
      ((S.boundary S.length).map fun D => D.comap c.auxDef_109))
    (h_step_9637 : AuxNs982.AuxNs526 (sheafDef_13 T S (S.ideal S.length) T.mult))
    (h_step_21791 : AuxNs982.AuxNs526
      (sheafDef_13 T' S' (S'.ideal S'.length) T'.mult)) :
    AuxNs3978 c.auxDef_109
      (auxDef_8669 hinv (sheafDef_13 T' S' (S'.ideal S'.length) T'.mult)).toAuxStruct71
      (auxDef_8669 hinv (sheafDef_13 T S (S.ideal S.length) T.mult)).toAuxStruct71 := by
  have h_step_30676 := AuxNs4130.aux_le_lem_9393 aux_sym_6613 T hT S
  have h_step_18696 := AuxNs4130.aux_lem_20047 aux_sym_6613 T hT S
  have h_step_43429 : AuxNs982.AuxNs526
      (sheafDef_13 T' S' ((S.ideal S.length).comap c.auxDef_109) T.mult) :=
    of_sheaf_lem_32 T' S' (S'.ideal S'.length)
      ((S.ideal S.length).comap c.auxDef_109) T'.mult T.mult h_step_13511 h_step_5457 h_step_21791
  have h_step_7688 := hbc.fld_1203 (AuxNs4672.auxDef_5428 g S S' c h_step_30676 h_step_18696) h_step_9637
    (S'.boundary S'.length) h_step_18962.symm h_step_43429
  exact of_sheaf_lem_40 hinv T T' S S' c.auxDef_109 (S.ideal S.length)
    T.mult ((S.ideal S.length).comap c.auxDef_109) (S'.ideal S'.length) T.mult T'.mult h_step_13511.symm
    h_step_5457.symm h_step_7688

private theorem of_comap_lem_8 (hG : AuxNs4678.{u})
    (hinv : SchemeSheafListStruct6.{u}) (n : ℕ)
    (A B : AuxNs588.{u}) (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hT' : T'.AuxNs91) (hdim : T.dim ≤ n) (h_step_302 : T'.dim ≤ n)
    (h_step_5457 : T'.mult = T.mult) (h_step_30888 : T'.ideal = T.ideal.comap g)
    (h_step_19076 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535) :
    AuxNs3978 g (auxDef_7918 hinv T' (aux_sym_8185 T' A)).toAuxStruct71
      (auxDef_7918 hinv T (aux_sym_8185 T A)).toAuxStruct71 := by
  classical
  by_cases hemp : aux_sym_2398 T'.ideal T'.mult = ∅
  · have hU : (auxDef_7918 hinv T' (aux_sym_8185 T' A)).toAuxStruct71.length = 0 :=
      aux_eq_zero_lem_383 hinv T' A hemp
    have h_step_55447 : ∀ i : ℕ, i < (auxDef_7918 hinv T (aux_sym_8185 T A)).toAuxStruct71.length →
        ∀ z : ↥((auxDef_7918 hinv T (aux_sym_8185 T A)).toAuxStruct71.auxDef_136 i),
          z ∈ ((auxDef_7918 hinv T (aux_sym_8185 T A)).toAuxStruct71.center i).support →
          ∀ y : ↥T'.scheme,
            g.base y ≠ ((auxDef_7918 hinv T (aux_sym_8185 T A)).toAuxStruct71.aux_sym_535 i).base z := by
      intro i hi z hz y hcon
      have hz' : z ∈ aux_sym_2398 ((auxDef_7918 hinv T (aux_sym_8185 T A)).ideal i) T.mult :=
        (auxDef_7918 hinv T (aux_sym_8185 T A)).fld_1330 i hi hz
      have h_step_2030 := aux_mem_lem_2659 hG hinv T hT (auxDef_7918 hinv T (aux_sym_8185 T A)) i
        (le_of_lt hi) z hz'
      rw [← hcon] at h_step_2030
      have h_step_32391 := comap_eq_of_scheme_sheaf_lem_169 hinv A n T hT g T'.base T'.aux_sym_535 hbc T.ideal y
      have hmem : y ∈ aux_sym_2398 T'.ideal T'.mult := by
        rw [iff_of_sheaf_lem_16, h_step_30888, h_step_5457, h_step_32391]
        exact (iff_of_sheaf_lem_16 T.ideal T.mult (g.base y)).1 h_step_2030
      rw [hemp] at hmem
      simp only [Set.mem_empty_iff_false] at hmem
    obtain ⟨cc⟩ := nonempty_of_scheme_lem_8 g hbc.flat
      (auxDef_7918 hinv T (aux_sym_8185 T A)).toAuxStruct71
      (auxDef_7918 hinv T' (aux_sym_8185 T' A)).toAuxStruct71 hU h_step_55447
    exact cc.aux_lem_1567
  · have h_step_4678 : (aux_sym_2398 T'.ideal T'.mult).Nonempty := Set.nonempty_iff_ne_empty.2 hemp
    have h_step_9666 : (aux_sym_2398 T.ideal T.mult).Nonempty := by
      rcases Set.eq_empty_or_nonempty (aux_sym_2398 T.ideal T.mult) with h | h
      · exfalso
        apply hemp
        rw [h_step_30888, h_step_5457]
        exact comap_eq_of_scheme_lem_13 hinv A n T hT g T'.base T'.aux_sym_535 hbc h
      · exact h
    obtain ⟨f', hc⟩ := comap_exists_lem_2 hG hinv n A B hspec T T' g hT hT'
      hdim h_step_302 h_step_5457 h_step_30888 h_step_19076 hbc (aux_sym_8295 T (aux_sym_3614 hinv T (aux_sym_8185 T A)) + 1)
    have h_step_13398 : ¬ auxDef_5721 T
        (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A))
          (aux_sym_8295 T (aux_sym_3614 hinv T (aux_sym_8185 T A)) + 1)) := by
      rw [← aux_lem_32024 hinv T (aux_sym_8185 T A)]
      exact aux_lem_6393 hG hinv hspec hT hdim
    have h_step_549 : ¬ auxDef_5721 T'
        (auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f') := by
      obtain ⟨c0, h1, h2⟩ := hc
      intro hcont
      exact h_step_13398 (of_comap_lem_2 hG hinv n A T T' g hT hT' hdim h_step_302 h_step_5457
        h_step_30888 h_step_19076 hbc _ _ c0 h1 h2 hcont)
    have h_step_19794 : ¬ auxDef_5721 T'
        (auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A))
          (aux_sym_8295 T' (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) + 1)) := by
      rw [← aux_lem_32024 hinv T' (aux_sym_8185 T' A)]
      exact aux_lem_6393 hG hinv hspec hT' h_step_302
    have h_step_39853 : auxDef_14133 hinv T' (aux_sym_8185 T' A) (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f'
        = auxDef_11198 hinv T' (aux_sym_8185 T' A) := by
      rw [aux_lem_32024 hinv T' (aux_sym_8185 T' A)]
      rcases le_total f' (aux_sym_8295 T' (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) + 1) with h | h
      · exact (aux_le_lem_2527 hinv T' (aux_sym_8185 T' A)
          (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) f' h_step_549 _ h).symm
      · exact aux_le_lem_2527 hinv T' (aux_sym_8185 T' A)
          (aux_sym_3614 hinv T' (aux_sym_8185 T' A)) _ h_step_19794 f' h
    obtain ⟨c, h_step_13511, h_step_18962⟩ := comap_eq_lem_4 g _ _ _ _ h_step_39853
      (aux_lem_32024 hinv T (aux_sym_8185 T A)).symm hc
    have h_step_9637 : AuxNs982.AuxNs526
        (sheafDef_13 T (auxDef_11198 hinv T (aux_sym_8185 T A))
          ((auxDef_11198 hinv T (aux_sym_8185 T A)).ideal (auxDef_11198 hinv T (aux_sym_8185 T A)).length) T.mult) :=
      aux_lem_30591 hG hinv hspec hT hdim
    have h_step_21791 : AuxNs982.AuxNs526
        (sheafDef_13 T' (auxDef_11198 hinv T' (aux_sym_8185 T' A))
          ((auxDef_11198 hinv T' (aux_sym_8185 T' A)).ideal
            (auxDef_11198 hinv T' (aux_sym_8185 T' A)).length) T'.mult) :=
      aux_lem_30591 hG hinv hspec hT' h_step_302
    have hIP := of_comap_lem_12 hinv hG.fld_1983 n A
      T T' g hT hbc (auxDef_11198 hinv T (aux_sym_8185 T A)) (auxDef_11198 hinv T' (aux_sym_8185 T' A)) c h_step_5457
      h_step_13511 h_step_18962 h_step_9637 h_step_21791
    obtain ⟨cc⟩ := hIP.nonempty_of_scheme_lem_2
    rw [aux_eq_lem_6294 hinv T (aux_sym_8185 T A) h_step_9666, aux_eq_lem_6294 hinv T' (aux_sym_8185 T' A) h_step_4678,
      aux_lem_815 hinv T A, aux_lem_815 hinv T' A]
    exact of_scheme_sheaf_lem_152 g (auxDef_11198 hinv T (aux_sym_8185 T A)) (auxDef_11143 hinv T A)
      (auxDef_11198 hinv T' (aux_sym_8185 T' A)) (auxDef_11143 hinv T' A) hinv c
      (AuxNs4672.toAuxStruct29 cc)

theorem comap_of_scheme_sheaf_lem_67 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u}) (n : ℕ)
    (A B : AuxNs588.{u}) (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    (T : AuxNs6492.{u}) (hT : T.AuxNs91) (hdim : T.dim ≤ n)
    {Y : Scheme.{u}} (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hE : AuxNs6492.AuxNs1775 E' (T.boundary.map fun D => D.comap g))
    (hT' : (AuxNs6492.mk k' Y q (T.ideal.comap g) T.mult E').AuxNs91)
    (h_step_302 : (AuxNs6492.mk k' Y q (T.ideal.comap g) T.mult E').dim ≤ n)
    (hbc : SchemeStruct10 hinv A n T g k' q) :
    AuxNs3978 g
      (auxDef_7918 hinv (AuxNs6492.mk k' Y q (T.ideal.comap g) T.mult E')
        (aux_sym_8185 (AuxNs6492.mk k' Y q (T.ideal.comap g) T.mult E') A)).toAuxStruct71
      (auxDef_7918 hinv T (aux_sym_8185 T A)).toAuxStruct71 :=
  of_comap_lem_8 hG hinv n A B hspec T
    (AuxNs6492.mk k' Y q (T.ideal.comap g) T.mult E') g hT hT' hdim h_step_302 rfl rfl hE hbc

theorem of_scheme_sheaf_lem_230 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (n : ℕ) (A B : AuxNs588.{u}) (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    (T : AuxNs6492.{u}) (hT : T.AuxNs91) (hdim : T.dim ≤ n)
    {Y : Scheme.{u}} (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hE : AuxNs6492.AuxNs1775 E' (T.boundary.map fun D => D.comap g))
    (hT' : ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E').AuxNs91)
    (h_step_302 : ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E').dim ≤ n)
    (hbc : SchemeStruct10 hinv A n T g k' q) :
    AuxNs3978 g
      (auxDef_7918 hinv ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E')
        (aux_sym_8185 ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E') A)).toAuxStruct71
      (auxDef_7918 hinv T (aux_sym_8185 T A)).toAuxStruct71 := by
  have aux_sym_10464 : (AuxNs6492.mk k' Y q (T.ideal.comap g) T.mult E').AuxNs91 := hT'
  have h_step_16001 : (AuxNs6492.mk k' Y q (T.ideal.comap g) T.mult E').dim ≤ n := h_step_302
  exact comap_of_scheme_sheaf_lem_67 hG hinv n A B hspec T hT hdim k' q g E' hE aux_sym_10464 h_step_16001 hbc

end AuxNs6572

end
