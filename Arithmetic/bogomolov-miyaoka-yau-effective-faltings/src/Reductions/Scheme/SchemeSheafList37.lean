import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList46
import Reductions.Scheme.SchemeSheafRingHomDefs
import Reductions.Scheme.SchemeSheafComapLe7
import Reductions.Scheme.SchemeSheafIdealIff2
import Reductions.Scheme.SchemeSheafListDefs11
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafListEq27
import Reductions.Scheme.SchemeSheafListEq20
import Reductions.Scheme.SchemeSheafIdeal14
import Reductions.Scheme.SchemeSheafList3
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem AuxStruct71.of_scheme_lem_498 {X : Scheme.{u}} (B B' : AuxStruct71 X)
    (h : B.length = 0) (h' : B'.length = 0) : B.AuxNs202 B' := by
  have hl : (AuxStruct155.auxDef_8343 B).length = 0 := by
    rw [AuxStruct155.aux_eq_lem_3588]; exact h
  have hl' : (AuxStruct155.auxDef_8343 B').length = 0 := by
    rw [AuxStruct155.aux_eq_lem_3588]; exact h'
  have hz : ∀ i : ℕ, i ≤ (AuxStruct155.auxDef_8343 B).length → i = 0 := by
    intro i hi
    rw [hl] at hi
    exact Nat.le_zero.mp hi
  have h_step_52247 : ∀ p : (AuxStruct155.auxDef_8343 B).obj 0 = (AuxStruct155.auxDef_8343 B).obj 0,
      eqToIso p = Iso.refl ((AuxStruct155.auxDef_8343 B).obj 0) := fun _ => rfl
  have h_step_25196 : ∀ p : (AuxStruct155.auxDef_8343 B').obj 0 = (AuxStruct155.auxDef_8343 B').obj 0,
      eqToIso p = Iso.refl ((AuxStruct155.auxDef_8343 B').obj 0) := fun _ => rfl
  have key : (AuxStruct155.auxDef_8343 B).auxDef_203.AuxNs202 (AuxStruct155.auxDef_8343 B').auxDef_203 := by
    refine AuxStruct155.of_scheme_comap_lem_7 (AuxStruct155.auxDef_8343 B) (AuxStruct155.auxDef_8343 B')
      (by rw [hl, hl'])
      (fun i hi => eqToIso (congrArg (AuxStruct155.auxDef_8343 B).obj (hz i hi)) ≪≫
        (AuxStruct155.auxDef_8343 B).isoZero ≪≫ (AuxStruct155.auxDef_8343 B').isoZero.symm ≪≫
          eqToIso (congrArg (AuxStruct155.auxDef_8343 B').obj (hz i hi).symm)) ?_ ?_ ?_
    · simp only [h_step_52247, h_step_25196, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Category.assoc,
        Category.id_comp, Category.comp_id, Iso.inv_hom_id]
    · intro i hi
      exact absurd hi (by rw [hl]; exact Nat.not_lt_zero i)
    · intro i hi
      exact absurd hi (by rw [hl]; exact Nat.not_lt_zero i)
  exact ((AuxStruct155.of_scheme_lem_515 B).symm.trans key).trans (AuxStruct155.of_scheme_lem_515 B')

theorem AuxNs3839.of_scheme_sheaf_lem_212 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (d d' : AuxNs3839 p I m E) (h : d = d') :
    d.auxDef_2183.toAuxStruct71.AuxNs202 d'.auxDef_2183.toAuxStruct71 := by
  subst h
  exact AuxStruct71.of_scheme_lem_83 _

theorem of_scheme_sheaf_lem_227 (f : AuxNs588.{u}) (T : AuxNs6492.{u})
    (p : T.scheme ⟶ Spec (CommRingCat.of T.base)) (I : T.scheme.IdealSheafData) (m : ℕ)
    (E : List T.scheme.IdealSheafData) (hp : p = T.aux_sym_535) (hI : I = T.ideal)
    (hm : m = T.mult) (hE : E = T.boundary) :
    (f { base := T.base, instField := T.instField, scheme := T.scheme, aux_sym_535 := p,
          ideal := I, mult := m, boundary := E }).toAuxStruct71.AuxNs202 (f T).toAuxStruct71 := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact AuxStruct71.of_scheme_lem_83 _

theorem AuxNs4161.eq_of_scheme_sheaf_lem_216 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {N : X.IdealSheafData} {μ : ℕ}
    {E : List X.IdealSheafData} (s : AuxNs4161 p N μ E) (i : ℕ) :
    s.sheafComapDef_7 ⊤ μ i = ⊤ := by
  induction i with
  | zero =>
      rw [AuxNs4161.comap_eq_of_sheaf_lem_17]
      simp
  | succ n ih =>
      rw [AuxNs4161.comap_of_sheaf_lem_20, ih, Nat.sub_self, pow_zero, mul_one]
      simp

private theorem eq_of_scheme_sheaf_lem_163 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs3839 p I m E)
    (t : AuxNs3839 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : SchemeSheafListStruct6.{u}) (ht : 0 < t.length)
    (h : aux_sym_2398 (t.ideal t.length) m = ∅) :
    aux_sym_2398 ((s.auxDef_279 t hinv).ideal (s.auxDef_279 t hinv).length) m = ∅ := by
  have hlen : (s.auxDef_279 t hinv).length = s.length + t.length :=
    AuxNs3839.aux_lem_27339 s t hinv
  rw [hlen, AuxNs3839.comap_lem_55 s t hinv ht]
  exact comap_eq_of_scheme_sheaf_lem_120 _ _ _ h

theorem aux_lem_14987 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (h_step_16576 : AuxStruct174 hinv) {n : ℕ} {A B : AuxNs588.{u}}
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (hdim : T.dim ≤ n) (hE : T.boundary = [])
    (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) :
    (auxDef_7918 hinv T (aux_sym_8185 T A)).toAuxStruct71.AuxNs202 (A T).toAuxStruct71 := by
  by_cases hcs : aux_sym_2398 T.ideal T.mult = ∅
  · exact AuxStruct71.of_scheme_lem_498 _ _
      (aux_eq_zero_lem_383 hinv T A hcs)
      (hspec.fld_2097 T hT hdim h_step_26621 hcs)
  · obtain ⟨x₁, hx₁⟩ : (aux_sym_2398 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    have : Nonempty ↥T.scheme := ⟨x₁⟩
    obtain ⟨x₀, hx₀⟩ := eq_of_sheaf_lem_52 T.ideal h_step_26621
    have hmax : sheafDef_11 T.ideal = T.mult := by
      refine le_antisymm ?_ ?_
      · have h := h_step_26621 x₀
        rw [hx₀] at h
        exact_mod_cast h
      · have h1 : (T.mult : ℕ∞) ≤ aux_sym_9990 T.ideal x₁ := hx₁
        have h2 := le_of_sheaf_lem_6 T.ideal h_step_26621 x₁
        have h3 : (T.mult : ℕ∞) ≤ ((sheafDef_11 T.ideal : ℕ) : ℕ∞) := le_trans h1 h2
        exact_mod_cast h3
    have h_step_35628 : sheafDef_22 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)
        = T.ideal :=
      hG.aux_eq_lem_611 T hT hE
    have hμ0 : auxDef_8301 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)
        = T.mult := by
      have h := congrArg (fun N => sheafDef_11 N) h_step_35628
      exact h.trans hmax
    have hmem : ((auxDef_8301 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) : ℕ) : ℕ∞)
        ≤ aux_sym_9990 (sheafDef_22 T
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)) x₁ := by
      rw [hμ0, h_step_35628]
      exact hx₁
    have hcont : auxDef_10548 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) :=
      ⟨le_of_eq hμ0.symm, ⟨x₁, hmem⟩⟩
    have hlt := aux_lt_lem_69 hG hinv hspec hT hdim
      (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) hcont
    rw [hμ0] at hlt
    have hnot : ¬ auxDef_10548 T (auxDef_12498 hinv T (aux_sym_8185 T A)
        (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)) := by
      intro hc
      have h1 : T.mult ≤ auxDef_8301 T (auxDef_12498 hinv T (aux_sym_8185 T A)
        (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)) := hc.1
      omega
    have aux_sym_6647 : auxDef_11941 hinv T (aux_sym_8185 T A) 0
        = schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary := by
      simp only [auxDef_11941]
    have h_step_1692 : ∀ j : ℕ, auxDef_10548 T (auxDef_11941 hinv T (aux_sym_8185 T A) j) →
        auxDef_11941 hinv T (aux_sym_8185 T A) (j + 1)
          = auxDef_12498 hinv T (aux_sym_8185 T A) (auxDef_11941 hinv T (aux_sym_8185 T A) j) := by
      intro j hj
      simp only [auxDef_11941]
      split_ifs with h
      · rfl
      · exact absurd hj h
    have h_step_6973 : ∀ j : ℕ, ¬ auxDef_10548 T (auxDef_11941 hinv T (aux_sym_8185 T A) j) →
        auxDef_11941 hinv T (aux_sym_8185 T A) (j + 1) = auxDef_11941 hinv T (aux_sym_8185 T A) j := by
      intro j hj
      simp only [auxDef_11941]
      split_ifs with h
      · exact absurd h hj
      · rfl
    have h_step_7790 : ∀ j : ℕ, auxDef_11941 hinv T (aux_sym_8185 T A) (j + 1)
        = auxDef_12498 hinv T (aux_sym_8185 T A)
            (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) := by
      intro j
      induction j with
      | zero =>
          rw [h_step_1692 0 (by rw [aux_sym_6647]; exact hcont), aux_sym_6647]
      | succ j ih =>
          rw [h_step_6973 (j + 1) (by rw [ih]; exact hnot), ih]
    have h_step_55552 : aux_sym_3614 hinv T (aux_sym_8185 T A)
        = auxDef_12498 hinv T (aux_sym_8185 T A)
            (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) := by
      simp only [aux_sym_3614]
      exact h_step_7790 _
    have h_step_9756 := aux_lem_5343 hG hinv hspec hT hdim
      (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) hcont
    have h_step_6260 : 0 < (auxDef_13701 hG hspec hT hdim
        (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) hcont).length := by
      rw [aux_lem_8758 hG hspec hT hdim _ hcont]
      exact aux_lt_lem_678 hG hspec hT hdim _ hcont
    have hcong : ∀ (Y : Scheme.{u}) (d : AuxStruct155 Y) (I₁ I₂ : Y.IdealSheafData) (m₁ m₂ j : ℕ),
        I₁ = I₂ → m₁ = m₂ → d.schemeSheafComapDef_4 I₁ m₁ j = d.schemeSheafComapDef_4 I₂ m₂ j := by
      intro Y d I₁ I₂ m₁ m₂ j h1 h2
      rw [h1, h2]
    have h_step_17750 : ∀ (Y : Scheme.{u}) (aux_sym_3313 : Y.IdealSheafData) (m₁ m₂ : ℕ), m₁ = m₂ →
        aux_sym_2398 aux_sym_3313 m₁ = ∅ → aux_sym_2398 aux_sym_3313 m₂ = ∅ := by
      intro Y aux_sym_3313 m₁ m₂ h hh
      subst h
      exact hh
    have hTop : (auxDef_10679 T
        (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)).AuxNs91 :=
      aux_lem_18368 hG hT _ hcont
    have h_step_46508 : (auxDef_10679 T
        (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)).dim ≤ n :=
      le_trans (le_of_sheaf_lem_23 hG hT _ _ _) hdim
    have h_step_28427 : (auxDef_10679 T
        (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)).auxDef_7325 := by
      rw [AuxNs6492.auxDef_7325.eq_def]
      intro x
      exact aux_le_lem_4815 hG hT
        (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) x
    have h_step_45005 : AuxNs4161.auxDef_11702
        (A (auxDef_10679 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary))) :=
      hspec.aux_sym_1737 _ hTop h_step_46508 h_step_28427
    have h_step_26588 : aux_sym_2398
        ((A (auxDef_10679 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary))).ideal
          (A (auxDef_10679 T
            (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary))).length) T.mult = ∅ := by
      have h := (AuxNs4161.aux_iff_lem_1403 _).mp h_step_45005
      rw [AuxNs4161.aux_eq_lem_7390] at h
      exact h_step_17750 _ _ _ _ hμ0 h
    have aux_sym_8526 : (auxDef_13701 hG hspec hT hdim
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) hcont).ideal
        (auxDef_13701 hG hspec hT hdim
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) hcont).length
        = (A (auxDef_10679 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary))).ideal
          (A (auxDef_10679 T
            (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary))).length := by
      have h1 := AuxNs3839.eq_of_scheme_sheaf_lem_193
        (AuxNs3839.aux_decl_829
          (A (auxDef_10679 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary))))
        (A (auxDef_10679 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary))).length
        (le_of_eq (AuxNs3839.aux_eq_lem_11218 _).symm)
      have h2 := AuxNs3839.aux_eq_lem_15203
        (A (auxDef_10679 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)))
        (A (auxDef_10679 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary))).length
      have h3 := hcong _
        (AuxNs3839.aux_decl_829
          (A (auxDef_10679 T
            (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)))).toAuxStruct155
        ((schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary).ideal
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary).length)
        (sheafDef_22 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary))
        T.mult (auxDef_8301 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary))
        (A (auxDef_10679 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary))).length
        h_step_35628.symm hμ0.symm
      exact h3.trans (h1.trans h2)
    have aux_sym_4939 : aux_sym_2398 ((auxDef_13701 hG hspec hT hdim
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) hcont).ideal
        (auxDef_13701 hG hspec hT hdim
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) hcont).length) T.mult = ∅ := by
      rw [aux_sym_8526]
      exact h_step_26588
    have aux_sym_7803 : aux_sym_2398 ((auxDef_12498 hinv T (aux_sym_8185 T A)
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)).ideal
        (auxDef_12498 hinv T (aux_sym_8185 T A)
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)).length) T.mult = ∅ := by
      rw [h_step_9756]
      exact eq_of_scheme_sheaf_lem_163 _ _ hinv h_step_6260 aux_sym_4939
    have h_step_4146 : ∀ (Y : Scheme.{u}) (N : Y.IdealSheafData),
        sheafDef_16 N (∅ : Set ↥Y) = 0 := by
      intro Y N
      rw [sheafDef_16.eq_def]
      simp
    have h_step_20861 : ¬ auxDef_5721 T (auxDef_12498 hinv T (aux_sym_8185 T A)
        (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)) := by
      intro hc
      have h1 : 1 ≤ sheafDef_16
          (sheafDef_22 T (auxDef_12498 hinv T (aux_sym_8185 T A)
            (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)))
          (aux_sym_2398 ((auxDef_12498 hinv T (aux_sym_8185 T A)
            (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)).ideal
            (auxDef_12498 hinv T (aux_sym_8185 T A)
              (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)).length) T.mult) := hc
      rw [aux_sym_7803, h_step_4146] at h1
      omega
    have h_step_12242 : ¬ auxDef_5721 T (aux_sym_3614 hinv T (aux_sym_8185 T A)) := by
      rw [h_step_55552]
      exact h_step_20861
    have h_step_7335 : ∀ (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) (j : ℕ),
        ¬ auxDef_5721 T (auxDef_14133 hinv T (aux_sym_8185 T A) s j) →
        auxDef_14133 hinv T (aux_sym_8185 T A) s (j + 1)
          = auxDef_14133 hinv T (aux_sym_8185 T A) s j := by
      intro s j hj
      simp only [auxDef_14133]
      split_ifs with h
      · exact absurd h hj
      · rfl
    have hp2 : ∀ j : ℕ, auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) j
        = aux_sym_3614 hinv T (aux_sym_8185 T A) := by
      intro j
      induction j with
      | zero => simp only [auxDef_14133]
      | succ j ih =>
          rw [h_step_7335 _ j (by rw [ih]; exact h_step_12242), ih]
    have h_step_46262 : auxDef_11198 hinv T (aux_sym_8185 T A) = aux_sym_3614 hinv T (aux_sym_8185 T A) := by
      simp only [auxDef_11198]
      exact hp2 _
    have aux_sym_7114 : aux_sym_2398 ((auxDef_11198 hinv T (aux_sym_8185 T A)).ideal
        (auxDef_11198 hinv T (aux_sym_8185 T A)).length) T.mult = ∅ := by
      rw [h_step_46262, h_step_55552]
      exact aux_sym_7803
    have h_step_51407 : (auxDef_11143 hinv T A).length = 0 := by
      show (AuxNs3839.aux_decl_829
        (auxDef_8669 hinv (auxDef_1496 hinv T A))).length = 0
      rw [AuxNs3839.aux_eq_lem_11218]
      exact h_step_16576.fld_2097 _
        (aux_lem_30591 hG hinv hspec hT hdim) aux_sym_7114
    have hAlg : auxDef_7918 hinv T (aux_sym_8185 T A)
        = (auxDef_6762 hinv T (aux_sym_8185 T A)).auxDef_2183 := by
      unfold auxDef_7918
      rw [if_neg hcs]
    rw [hAlg]
    have e1 : ((auxDef_6762 hinv T (aux_sym_8185 T A)).auxDef_2183).toAuxStruct71.AuxNs202
        ((auxDef_11198 hinv T (aux_sym_8185 T A)).auxDef_2183).toAuxStruct71 := by
      rw [aux_lem_815 hinv T A]
      exact AuxNs3839.of_scheme_sheaf_lem_251 _ _ hinv h_step_51407
    have e2 : ((auxDef_11198 hinv T (aux_sym_8185 T A)).auxDef_2183).toAuxStruct71.AuxNs202
        ((auxDef_13701 hG hspec hT hdim
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)
          hcont).auxDef_2183).toAuxStruct71 := by
      rw [h_step_46262, h_step_55552, h_step_9756]
      exact AuxNs3839.of_scheme_sheaf_lem_173 T.aux_sym_535 T.ideal T.mult T.boundary _ hinv
    have aux_sym_7858 : ((auxDef_13701 hG hspec hT hdim
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)
          hcont).auxDef_2183).toAuxStruct71.AuxNs202
        (A (auxDef_10679 T
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary))).toAuxStruct71 := by
      simp only [auxDef_13701, AuxStruct155.aux_eq_lem_1208,
        AuxNs3839.aux_eq_lem_9281]
      exact AuxStruct155.of_scheme_lem_515 _
    have aux_sym_755 : (A (auxDef_10679 T
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary))).toAuxStruct71.AuxNs202
        (A T).toAuxStruct71 :=
      of_scheme_sheaf_lem_227 A T
        ((schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary).proj
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary).length ≫ T.aux_sym_535)
        (sheafDef_22 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary))
        (auxDef_8301 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary))
        ((schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary).boundary
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary).length)
        (by rw [eq_of_scheme_sheaf_lem_134, Category.id_comp]) h_step_35628 hμ0 rfl
    exact e1.trans (e2.trans (aux_sym_7858.trans aux_sym_755))

end AuxNs6572

end
