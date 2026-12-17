import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafComap14
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmodule5
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafList10
import Reductions.Scheme.SchemeSheafList55
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafListEq6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

private theorem comap_eq_of_scheme_sheaf_lem_85 {F : ℕ → Scheme.{u}} (K : ∀ i : ℕ, (F i).IdealSheafData)
    {a b : ℕ} (h : a = b) : (K b).comap (eqToHom (congrArg F h)) = K a := by
  subst h
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _

private theorem aux_sym_10204 {A B C D : Scheme.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {k : C ⟶ D} (sq : IsPullback f g h k) [AlgebraicGeometry.Smooth k] :
    AlgebraicGeometry.Smooth f :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth) sq.flip inferInstance

private theorem of_scheme_lem_156 {A B C D : Scheme.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {k : C ⟶ D} (sq : IsPullback f g h k) [AlgebraicGeometry.Flat k] :
    AlgebraicGeometry.Flat f :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) sq.flip inferInstance

private theorem of_scheme_lem_326 {P A C B : Scheme.{u}} (e : P ⟶ A) [IsIso e]
    (ψ : A ⟶ C) (h : C ⟶ B) (φ : A ⟶ B) (hψ : ψ ≫ h = φ)
    (huniq : ∀ (T : Scheme.{u}) (v : T ⟶ A) (u : T ⟶ C), u ≫ h = v ≫ φ → u = v ≫ ψ) :
    IsPullback (e ≫ ψ) e h φ := by
  have w : (e ≫ ψ) ≫ h = e ≫ φ := by rw [Category.assoc, hψ]
  refine IsPullback.of_isLimit' ⟨w⟩
    (Limits.PullbackCone.IsLimit.mk w (fun s => s.snd ≫ inv e) ?_ ?_ ?_)
  · intro s
    have h1 := huniq s.pt s.snd s.fst s.condition
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    exact h1.symm
  · intro s
    simp
  · intro s m _ aux_sym_3668
    rw [← aux_sym_3668]
    simp

private theorem scheme_le_of_comap_lem {A B : Scheme.{u}} (φ : A ⟶ B) (c : AuxStruct71 B)
    (hinv : ∀ i : ℕ, i < c.length → ∀ ψ : A ⟶ c.auxDef_136 i,
      ψ ≫ c.aux_sym_535 i = φ → (c.center i).comap ψ = ⊤) :
    ∀ i : ℕ, i ≤ c.length → ∃ ψ : A ⟶ c.auxDef_136 i, ψ ≫ c.aux_sym_535 i = φ ∧
      ∀ (T : Scheme.{u}) (v : T ⟶ A) (u : T ⟶ c.auxDef_136 i), u ≫ c.aux_sym_535 i = v ≫ φ →
        u = v ≫ ψ := by
  intro i
  induction i with
  | zero =>
    intro _
    have : IsIso (c.aux_sym_535 0) := by
      rw [AuxStruct71.aux_eq_lem_621]
      infer_instance
    refine ⟨φ ≫ CategoryTheory.inv (c.aux_sym_535 0), by simp, ?_⟩
    intro T v u h
    rw [← Category.assoc, ← h]
    simp
  | succ m ih =>
    intro hm
    obtain ⟨ψ, hψ, hu⟩ := ih (Nat.le_of_lt hm)
    have h_step_52370 : m < c.length := hm
    have htop : (c.center m).comap ψ = ⊤ := hinv m h_step_52370 ψ hψ
    have hbl : AuxNs5124 (c.aux_sym_1013 m) (c.center m) := c.aux_lem_28122 m h_step_52370
    have h_step_47782 : AuxNs5008 ((c.center m).comap ψ) := by
      rw [htop]
      exact sheaf_of_scheme_lem_3 _
    have h2 : c.aux_sym_1013 m ≫ c.aux_sym_535 m = c.aux_sym_535 (m + 1) := by
      rw [AuxStruct71.aux_eq_lem_9810]
      exact c.aux_eq_lem_4611 _
    refine ⟨hbl.lift ψ h_step_47782, ?_, ?_⟩
    · have h1 : hbl.lift ψ h_step_47782 ≫ c.aux_sym_1013 m = ψ := hbl.aux_eq_lem_187 ψ h_step_47782
      rw [← h2, ← Category.assoc, h1, hψ]
    · intro T v u h
      have h_step_7145 : u ≫ c.aux_sym_1013 m = v ≫ ψ := by
        refine hu T v (u ≫ c.aux_sym_1013 m) ?_
        rw [Category.assoc, h2]
        exact h
      have h_step_4982 : AuxNs5008 ((c.center m).comap (v ≫ ψ)) := by
        rw [Scheme.IdealSheafData.comap_comp, htop]
        exact aux_sym_7255 v
      refine hbl.aux_eq_lem_244 h_step_4982 h_step_7145 ?_
      rw [Category.assoc, hbl.aux_eq_lem_187 ψ h_step_47782]

private theorem comap_eq_of_scheme_sheaf_lem_63 {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : AuxStruct71 X'}
    {t : AuxStruct71 X} (c : AuxNs4672 φ t' t)
    (K : ∀ i : ℕ, (t.auxDef_136 i).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.auxDef_136 i))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = schemeSheafDef_9 (t.aux_sym_1013 i) (t.center i) (K i))
    (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i < c.idx j)
    (h_step_43945 : ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i)
    (L : (t'.auxDef_136 j).IdealSheafData)
    (h : L = (K i).comap (c.auxDef_10312 j hj i (le_of_lt hi))) :
    L = (K (i + 1)).comap (c.auxDef_10312 j hj (i + 1) hi) := by
  have hilt : i < t.length := lt_of_lt_of_le hi (c.aux_le_lem_3443 j hj)
  have : AlgebraicGeometry.IsNoetherian (t.auxDef_136 (i + 1)) := hN (i + 1) hilt
  have h_step_12407 : ((t.center i).comap (t.aux_sym_1013 i)).comap (c.auxDef_10312 j hj (i + 1) hi) = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← c.aux_eq_lem_8796 j hj i hi]
    exact c.comap_eq_lem_19 j hj i hi h_step_43945
  rw [h, hrec i hilt,
    AuxNs6572.comap_eq_of_scheme_sheaf_lem_157 (t.aux_sym_1013 i) (t.center i) (K i)
      (c.auxDef_10312 j hj (i + 1) hi) h_step_12407,
    ← Scheme.IdealSheafData.comap_comp, ← c.aux_eq_lem_8796 j hj i hi]

private theorem comap_le_of_scheme_sheaf_lem_7 {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : AuxStruct71 X'}
    {t : AuxStruct71 X} (c : AuxNs4672 φ t' t)
    (K : ∀ i : ℕ, (t.auxDef_136 i).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.auxDef_136 i))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = schemeSheafDef_9 (t.aux_sym_1013 i) (t.center i) (K i))
    (j : ℕ) (hj : j ≤ t'.length) (L : (t'.auxDef_136 j).IdealSheafData) (i₀ : ℕ) (hi₀ : i₀ ≤ c.idx j)
    (h_step_43945 : ∀ i : ℕ, i₀ ≤ i → i < c.idx j → ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i)
    (h : L = (K i₀).comap (c.auxDef_10312 j hj i₀ hi₀)) :
    ∀ i : ℕ, i₀ ≤ i → ∀ hi : i ≤ c.idx j, L = (K i).comap (c.auxDef_10312 j hj i hi) := by
  intro i hii
  induction i, hii using Nat.le_induction with
  | base => intro _; exact h
  | succ p hp ih =>
    intro hi
    have h_step_54241 : p < c.idx j := hi
    exact comap_eq_of_scheme_sheaf_lem_63 c K hN hrec j hj p h_step_54241 (h_step_43945 p hp h_step_54241) L (ih (le_of_lt h_step_54241))

private theorem comap_eq_of_scheme_sheaf_lem_127 {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : AuxStruct71 X'}
    {t : AuxStruct71 X} (c : AuxNs4672 φ t' t) [AlgebraicGeometry.Flat φ]
    (K : ∀ i : ℕ, (t.auxDef_136 i).IdealSheafData) (K' : ∀ j : ℕ, (t'.auxDef_136 j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.auxDef_136 i))
    (hN' : ∀ j : ℕ, j ≤ t'.length → AlgebraicGeometry.IsNoetherian (t'.auxDef_136 j))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = schemeSheafDef_9 (t.aux_sym_1013 i) (t.center i) (K i))
    (h_step_4366 : ∀ j : ℕ, j < t'.length →
      K' (j + 1) = schemeSheafDef_9 (t'.aux_sym_1013 j) (t'.center j) (K' j))
    (j : ℕ) (hj : j < t'.length)
    (h : K' j = (K (c.idx j)).comap (c.map j (le_of_lt hj))) :
    K' (j + 1) = (K (c.idx (j + 1))).comap (c.map (j + 1) hj) := by
  have h_step_32635 : c.idx j < t.length := c.fld_1214 j hj
  have : AlgebraicGeometry.IsNoetherian (t.auxDef_136 (c.idx j + 1)) := hN (c.idx j + 1) h_step_32635
  have : AlgebraicGeometry.IsNoetherian (t'.auxDef_136 (j + 1)) := hN' (j + 1) hj
  have : AlgebraicGeometry.Flat (c.map j (le_of_lt hj)) := c.aux_lem_31348 j (le_of_lt hj)
  have hsq := c.aux_sym_3721 j hj
  have key := AuxNs6572.comap_eq_of_scheme_sheaf_lem_159
    (t.aux_sym_1013 (c.idx j)) (c.map j (le_of_lt hj)) (t'.aux_sym_1013 j)
    (c.auxDef_10312 (j + 1) hj (c.idx j + 1) (c.fld_1596 j hj)) hsq
    (t.center (c.idx j)) (K (c.idx j)) (t.aux_lem_28122 (c.idx j) h_step_32635)
  have e1 : K (c.idx j + 1)
      = schemeSheafDef_9 (t.aux_sym_1013 (c.idx j)) (t.center (c.idx j)) (K (c.idx j)) :=
    hrec (c.idx j) h_step_32635
  have e2 : K' (j + 1)
      = (K (c.idx j + 1)).comap (c.auxDef_10312 (j + 1) hj (c.idx j + 1) (c.fld_1596 j hj)) := by
    rw [h_step_4366 j hj, e1, key, h, c.fld_176 j hj]
  have h_step_43945 : ∀ i : ℕ, c.idx j + 1 ≤ i → i < c.idx (j + 1) →
      ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i :=
    fun i h1 h2 => c.aux_lt_lem_1291 j hj i h1 h2
  have hfin := comap_le_of_scheme_sheaf_lem_7 c K hN hrec (j + 1) hj (K' (j + 1)) (c.idx j + 1)
    (c.fld_1596 j hj) h_step_43945 e2 (c.idx (j + 1)) (c.fld_1596 j hj) le_rfl
  rw [c.aux_eq_lem_5025 (j + 1) hj] at hfin
  exact hfin

private theorem comap_eq_of_scheme_sheaf_lem_112 {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : AuxStruct71 X'}
    {t : AuxStruct71 X} (c : AuxNs4672 φ t' t) [AlgebraicGeometry.Flat φ]
    (K : ∀ i : ℕ, (t.auxDef_136 i).IdealSheafData) (K' : ∀ j : ℕ, (t'.auxDef_136 j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.auxDef_136 i))
    (hN' : ∀ j : ℕ, j ≤ t'.length → AlgebraicGeometry.IsNoetherian (t'.auxDef_136 j))
    (aux_sym_6647 : K' 0 = (K 0).comap (c.auxDef_10312 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = schemeSheafDef_9 (t.aux_sym_1013 i) (t.center i) (K i))
    (h_step_4366 : ∀ j : ℕ, j < t'.length →
      K' (j + 1) = schemeSheafDef_9 (t'.aux_sym_1013 j) (t'.center j) (K' j)) :
    K' t'.length = (K t.length).comap c.auxDef_109 := by
  have main : ∀ (j : ℕ) (hj : j ≤ t'.length), K' j = (K (c.idx j)).comap (c.map j hj) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h_step_43945 : ∀ i : ℕ, 0 ≤ i → i < c.idx 0 → ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i :=
        fun i _ h2 => c.aux_lt_lem_682 i h2
      have hfin := comap_le_of_scheme_sheaf_lem_7 c K hN hrec 0 hj (K' 0) 0 (Nat.zero_le _) h_step_43945 aux_sym_6647
        (c.idx 0) (Nat.zero_le _) le_rfl
      rw [c.aux_eq_lem_5025 0 hj] at hfin
      exact hfin
    | succ m ih =>
      intro hj
      exact comap_eq_of_scheme_sheaf_lem_127 c K K' hN hN' hrec h_step_4366 m hj (ih (Nat.le_of_lt hj))
  have aux_sym_9899 := main t'.length le_rfl
  have h_step_19322 : c.auxDef_109 = c.map t'.length le_rfl ≫ eqToHom (congrArg t.auxDef_136 c.fld_128) := rfl
  rw [aux_sym_9899, h_step_19322, Scheme.IdealSheafData.comap_comp, comap_eq_of_scheme_sheaf_lem_85]
  exact c.fld_128

namespace AuxNs4672

section h_step_15004

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

theorem aux_lem_31885 {s' : AuxStruct71 X'} {s : AuxStruct71 X} (c : AuxNs4672 φ s' s)
    [AlgebraicGeometry.Smooth φ] (j : ℕ) (hj : j ≤ s'.length) :
    AlgebraicGeometry.Smooth (c.map j hj) :=
  aux_sym_10204 (c.isPullback j hj)

theorem aux_lem_770 {s' : AuxStruct71 X'} {s : AuxStruct71 X} (c : AuxNs4672 φ s' s)
    [AlgebraicGeometry.Smooth φ] : AlgebraicGeometry.Smooth c.auxDef_109 :=
  aux_sym_10204 c.aux_lem_13384

theorem aux_lem_17214 {s' : AuxStruct71 X'} {s : AuxStruct71 X} (c : AuxNs4672 φ s' s)
    [AlgebraicGeometry.Flat φ] : AlgebraicGeometry.Flat c.auxDef_109 :=
  of_scheme_lem_156 c.aux_lem_13384

end h_step_15004

section AuxNs3697

variable {k k' : Type u} [Field k] [Field k']
variable {X Y : Scheme.{u}}
variable {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')}
variable {g : Y ⟶ X}
variable {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
variable {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}

abbrev sheafComapDef_18 {S : AuxNs4161 p I m E} {S' : AuxNs4161 q I' m E'}
    (c : AuxNs4672 g S'.toAuxStruct71 S.toAuxStruct71)
    (K : ∀ i : ℕ, (S.auxDef_136 i).IdealSheafData) (K' : ∀ j : ℕ, (S'.auxDef_136 j).IdealSheafData)
    (j : ℕ) (hj : j ≤ S'.length) (i : ℕ) (hi : i ≤ c.idx j) : Prop :=
  K' j = (K i).comap (c.auxDef_10312 j hj i hi)

theorem comap_eq_of_sheaf_lem_15 {s : AuxNs3839 p I m E} {s' : AuxNs3839 q I' m E'}
    (d : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    [AlgebraicGeometry.Flat g]
    (K : ∀ i : ℕ, (s.obj i).IdealSheafData) (K' : ∀ j : ℕ, (s'.obj j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j))
    (aux_sym_6647 : K' 0 = (K 0).comap (d.auxDef_10312 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < s.length →
      K (i + 1) = schemeSheafDef_9 (s.map i) (s.center i) (K i))
    (h_step_4366 : ∀ j : ℕ, j < s'.length →
      K' (j + 1) = schemeSheafDef_9 (s'.map j) (s'.center j) (K' j)) :
    K' s'.length = (K s.length).comap d.auxDef_109 := by
  refine comap_eq_of_scheme_sheaf_lem_112 d K K' ?_ ?_ aux_sym_6647 ?_ ?_
  · intro i hi
    exact hN i hi
  · intro j hj
    exact hN' j hj
  · intro i hi
    rw [AuxNs3839.aux_eq_lem_12104, AuxNs3839.aux_eq_lem_8556]
    exact hrec i hi
  · intro j hj
    rw [AuxNs3839.aux_eq_lem_12104, AuxNs3839.aux_eq_lem_8556]
    exact h_step_4366 j hj

end AuxNs3697

end AuxNs4672

theorem of_scheme_comap_lem_3 {A B : Scheme.{u}} (φ : A ⟶ B)
    (n : AuxStruct71 A) (c : AuxStruct71 B) (hn : n.length = 0)
    (hinv : ∀ i : ℕ, i < c.length → ∀ ψ : A ⟶ c.auxDef_136 i,
      ψ ≫ c.aux_sym_535 i = φ → (c.center i).comap ψ = ⊤) :
    AuxNs3978 φ n c := by
  obtain ⟨ψ, hψ, huniq⟩ := scheme_le_of_comap_lem φ c hinv c.length le_rfl
  have hlt : ∀ j : ℕ, ¬ j < n.length := by
    intro j hj
    rw [hn] at hj
    exact Nat.not_lt_zero j hj
  refine AuxNs4672.aux_lem_1567
    { idx := fun _ => c.length
      map := fun j _ => n.aux_sym_535 j ≫ ψ
      fld_128 := rfl
      fld_1214 := fun j hj => absurd hj (hlt j)
      fld_1596 := fun j hj => absurd hj (hlt j)
      isPullback := ?_
      step := fun j hj => absurd hj (hlt j)
      fld_176 := fun j hj => absurd hj (hlt j)
      aux_sym_3232 := fun j hj => absurd hj (hlt j)
      omitted := ?_ }
  · intro j hj
    have hj0 : j = 0 := by
      rw [hn] at hj
      omega
    subst hj0
    have : IsIso (n.aux_sym_535 0) := by
      rw [AuxStruct71.aux_eq_lem_621]
      infer_instance
    exact of_scheme_lem_326 (n.aux_sym_535 0) ψ (c.aux_sym_535 c.length) φ hψ huniq
  · intro i hi _ z hz x' hcon
    obtain ⟨h_step_459, h_step_20690, h_step_7564⟩ := scheme_le_of_comap_lem φ c hinv i (le_of_lt hi)
    have htop : (c.center i).comap h_step_459 = ⊤ := hinv i hi h_step_459 h_step_20690
    obtain ⟨w, hw1, aux_sym_5848⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
        (f := c.aux_sym_535 i) (g := φ) (x := z) (y := x') hcon.symm
    have hfac : Limits.pullback.fst (c.aux_sym_535 i) φ
        = Limits.pullback.snd (c.aux_sym_535 i) φ ≫ h_step_459 :=
      h_step_7564 _ (Limits.pullback.snd (c.aux_sym_535 i) φ) (Limits.pullback.fst (c.aux_sym_535 i) φ)
        Limits.pullback.condition
    have hza : h_step_459.base ((Limits.pullback.snd (c.aux_sym_535 i) φ).base w) = z := by
      rw [← hw1]
      show (Limits.pullback.snd (c.aux_sym_535 i) φ ≫ h_step_459).base w
        = (Limits.pullback.fst (c.aux_sym_535 i) φ).base w
      rw [hfac]
    have key : (1 : ℕ∞) ≤ aux_sym_9990 ((c.center i).comap h_step_459)
        ((Limits.pullback.snd (c.aux_sym_535 i) φ).base w) := by
      refine le_trans ?_ (comap_le_of_scheme_sheaf_lem_20 h_step_459 (c.center i) _)
      show (1 : ℕ∞) ≤ aux_sym_9990 (c.center i) (h_step_459.base _)
      rw [hza]
      exact (iff_of_sheaf_lem_11 _ _).2 hz
    rw [htop, sheaf_eq_zero_lem] at key
    simp at key

namespace AuxNs2495

theorem comap_eq_of_sheaf_lem_19 {k : Type u} [Field k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)} {g : Y ⟶ X}
    [AlgebraicGeometry.Flat g]
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : AuxNs3839 p I m E) (s' : AuxNs3839 q I' m E')
    (d : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (H : X.IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j))
    (aux_sym_6647 : sheafComapDef_15 s' (H.comap g) 0 =
      (sheafComapDef_15 s H 0).comap (d.auxDef_10312 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < s.length →
      sheafComapDef_15 s H (i + 1) =
        schemeSheafDef_9 (s.map i) (s.center i) (sheafComapDef_15 s H i))
    (h_step_4366 : ∀ j : ℕ, j < s'.length →
      sheafComapDef_15 s' (H.comap g) (j + 1) =
        schemeSheafDef_9 (s'.map j) (s'.center j) (sheafComapDef_15 s' (H.comap g) j))
    (htop : sheafDef_29 s H = sheafComapDef_15 s H s.length)
    (h_step_32622 : sheafDef_29 s' (H.comap g) = sheafComapDef_15 s' (H.comap g) s'.length) :
    sheafDef_29 s' (H.comap g) = (sheafDef_29 s H).comap d.auxDef_109 := by
  rw [htop, h_step_32622]
  exact AuxNs4672.comap_eq_of_sheaf_lem_15 d (sheafComapDef_15 s H)
    (sheafComapDef_15 s' (H.comap g)) hN hN' aux_sym_6647 hrec h_step_4366

end AuxNs2495

end AuxNs6572
