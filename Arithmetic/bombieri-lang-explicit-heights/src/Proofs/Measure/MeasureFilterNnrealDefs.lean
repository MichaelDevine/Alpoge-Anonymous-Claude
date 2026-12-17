module

public import Proofs.General.AuxModule46
import Proofs.Measure.MeasureFilterEnnrealEq5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K]
structure AuxStruct247 (G : Type) [Group G] (M : aux_sym_3844.{0} K) extends AuxStruct26.AuxStruct247 G M.toAuxStruct26 where
  aux_sym_6360 : ∀ g ι [Fintype ι] (S : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := M) ((hom g).app ι S) = aux_sym_3844.aux_sym_6360 S
variable {G G' : Type} [Group G] [Group G'] {M N P : aux_sym_3844.{0} K}
def AuxStruct247.aux_sym_4638 (a : AuxStruct247 G M) (g : G) (x : M.F) : M.F := aux_sym_3844.aux_decl_926 (a.hom g) (a.aux_sym_6360 g Unit) x
def AuxStruct247.comp (a : AuxStruct247 G M) (ρ : G' →* G) : AuxStruct247 G' M where
  hom g := a.hom (ρ g)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
  aux_sym_6360 g := a.aux_sym_6360 (ρ g)
@[simp] theorem AuxStruct247.aux_eq_lem_15653 (a : AuxStruct247 G M) (ρ : G' →* G) (g x) : (a.comp ρ).aux_sym_4638 g x = a.aux_sym_4638 (ρ g) x := rfl

structure AuxNs1852 (a : AuxStruct247 G M) (b : AuxStruct247 G N) extends aux_sym_3844.AuxStruct334 M N where
  aux_sym_2144 : ∀ g ι [Fintype ι] (S : M.Sub ι), aux_sym_8744 ι ((a.hom g).app ι S) = (b.hom g).app ι (aux_sym_8744 ι S)
structure AuxNs651 (a : AuxStruct247 G M) (b : AuxStruct247 G N) where
  hom : M.toAuxStruct26.Hom N.toAuxStruct26
  aux_sym_6360 : ∀ ι [Fintype ι] (S : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := N) (hom.app ι S) = aux_sym_3844.aux_sym_6360 S
  aux_sym_2144 : ∀ g ι [Fintype ι] (S : M.Sub ι), hom.app ι ((a.hom g).app ι S) = (b.hom g).app ι (hom.app ι S)
variable {a : AuxStruct247 G M} {b : AuxStruct247 G N} {c : AuxStruct247 G P}
def AuxNs1852.aux_sym_4638 (d : AuxNs1852 a b) (x : M.F) : N.F := d.toAuxStruct334.aux_sym_4638 x
def AuxNs651.aux_sym_4638 (i : AuxNs651 a b) (x : M.F) : N.F := aux_sym_3844.aux_decl_926 i.hom (i.aux_sym_6360 Unit) x
theorem aux_eq_lem_1347 (φ : M.toAuxStruct26.Hom N.toAuxStruct26) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    φ.app (ι ⊕ κ) (A.aux_sym_6126 B) = (φ.app ι A).aux_sym_6126 (φ.app κ B) := φ.aux_eq_lem_1614 A B
def AuxNs651.aux_sym_10573 (i : AuxNs651 a b) : AuxNs1852 a b where
  aux_sym_8744 ι _ := ⟨i.hom.app ι, OrderHomClass.mono (i.hom.app ι)⟩
  aux_sym_6370 := i.aux_sym_6360
  aux_sym_6579 ι _ := (i.hom.app ι).map_top'
  map_le t A := (i.hom.aux_sym_2216 t A).ge
  le_comap t B := (i.hom.matrix_fld_24 t B).le
  aux_sym_8088 A B := aux_eq_lem_1347 i.hom A B
  aux_sym_2144 := i.aux_sym_2144
@[simp] theorem AuxNs651.aux_eq_lem_12887 (i : AuxNs651 a b) (x) : i.aux_sym_10573.aux_sym_4638 x = i.aux_sym_4638 x := rfl
def AuxNs1852.trans (d : AuxNs1852 a b) (d' : AuxNs1852 b c) : AuxNs1852 a c where
  aux_sym_8744 ι _ := (d'.aux_sym_8744 ι).comp (d.aux_sym_8744 ι)
  aux_sym_6370 ι _ A := (d'.aux_sym_6370 ι _).trans (d.aux_sym_6370 ι A)
  aux_sym_6579 ι _ := by simp [d.aux_sym_6579, d'.aux_sym_6579]
  map_le t A := (d'.map_le t _).trans ((d'.aux_sym_8744 _).mono (d.map_le t A))
  le_comap t B := ((d'.aux_sym_8744 _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  aux_sym_8088 A B := by simp [d.aux_sym_8088, d'.aux_sym_8088]
  aux_sym_2144 g ι _ S := by simp [d.aux_sym_2144, d'.aux_sym_2144]
@[simp] theorem AuxNs1852.aux_eq_lem_12140 (d : AuxNs1852 a b) (d' : AuxNs1852 b c) (x) :
    (d.trans d').aux_sym_4638 x = d'.aux_sym_4638 (d.aux_sym_4638 x) := rfl
def AuxNs651.trans (i : AuxNs651 a b) (i' : AuxNs651 b c) : AuxNs651 a c where
  hom := { app ι _ := (i'.hom.app ι).comp (i.hom.app ι)
           aux_sym_2216 t A := by simp [i.hom.aux_sym_2216, i'.hom.aux_sym_2216]
           matrix_fld_24 t A := by simp [i.hom.matrix_fld_24, i'.hom.matrix_fld_24] }
  aux_sym_6360 ι _ S := (i'.aux_sym_6360 ι _).trans (i.aux_sym_6360 ι S)
  aux_sym_2144 g ι _ S := by simp [i.aux_sym_2144, i'.aux_sym_2144]
@[simp] theorem AuxNs651.aux_eq_lem_12140 (i : AuxNs651 a b) (i' : AuxNs651 b c) (x) : (i.trans i').aux_sym_4638 x = i'.aux_sym_4638 (i.aux_sym_4638 x) := rfl
def AuxNs651.aux_sym_169 (a : AuxStruct247 G M) : AuxNs651 a a where
  hom := { app ι _ := BoundedLatticeHom.id _, aux_sym_2216 _ _ := rfl, matrix_fld_24 _ _ := rfl }
  aux_sym_6360 _ _ _ := rfl
  aux_sym_2144 _ _ _ _ := rfl
@[simp] theorem AuxNs651.aux_eq_lem_9979 (x) : (AuxNs651.aux_sym_169 a).aux_sym_4638 x = x := rfl
def AuxNs1852.aux_sym_81 (d : AuxNs1852 a b) (ρ : G' →* G) : AuxNs1852 (a.comp ρ) (b.comp ρ) :=
  { d.toAuxStruct334 with aux_sym_2144 := fun g => d.aux_sym_2144 (ρ g) }
def AuxNs651.aux_sym_81 (i : AuxNs651 a b) (ρ : G' →* G) : AuxNs651 (a.comp ρ) (b.comp ρ) :=
  { hom := i.hom, aux_sym_6360 := i.aux_sym_6360, aux_sym_2144 := fun g => i.aux_sym_2144 (ρ g) }
@[simp] theorem AuxNs1852.aux_eq_lem_2066 (d : AuxNs1852 a b) (ρ : G' →* G) (x) : (d.aux_sym_81 ρ).aux_sym_4638 x = d.aux_sym_4638 x := rfl
@[simp] theorem AuxNs651.aux_eq_lem_2066 (i : AuxNs651 a b) (ρ : G' →* G) (x) : (i.aux_sym_81 ρ).aux_sym_4638 x = i.aux_sym_4638 x := rfl

theorem AuxStruct247.aux_eq_lem_5438 (x : M.F) : a.aux_sym_4638 1 x = x := aux_sym_6440.ext (funext fun _ => a.one Unit _)
theorem AuxStruct247.aux_eq_lem_7609 (g h) (x : M.F) : a.aux_sym_4638 (g * h) x = a.aux_sym_4638 g (a.aux_sym_4638 h x) :=
  aux_sym_6440.ext (funext fun _ => a.mul g h Unit _)
theorem AuxNs1852.aux_eq_lem_14431 (d : AuxNs1852 a b) (g x) : d.aux_sym_4638 (a.aux_sym_4638 g x) = b.aux_sym_4638 g (d.aux_sym_4638 x) :=
  aux_sym_6440.ext (funext fun _ => d.aux_sym_2144 g Unit _)
theorem AuxNs651.aux_eq_lem_14431 (i : AuxNs651 a b) (g x) : i.aux_sym_4638 (a.aux_sym_4638 g x) = b.aux_sym_4638 g (i.aux_sym_4638 x) :=
  aux_sym_6440.ext (funext fun _ => i.aux_sym_2144 g Unit _)
theorem aux_eq_lem_13353 (d : aux_sym_3844.AuxStruct334 M N) : N.aux_sym_127 = M.aux_sym_127 := by
  rw [aux_sym_3844.aux_sym_127, aux_sym_3844.aux_sym_127, ← d.aux_sym_6370 Unit ⊤, d.aux_sym_6579]
section h_step_32092
variable (φ : M.toAuxStruct26.Hom N.toAuxStruct26) (h : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A)
theorem aux_lem_22905 : Isometry (aux_sym_3844.aux_decl_926 φ h) := aux_sym_3844.aux_lem_16599 φ h
theorem aux_eq_lem_5471 (x y) : aux_sym_6129 (aux_sym_3844.aux_decl_926 φ h x) (aux_sym_3844.aux_decl_926 φ h y) = aux_sym_6129 x y := aux_sym_3844.aux_eq_lem_5471 φ h x y
theorem aux_eq_lem_7493 (x) : aux_sym_2804 (aux_sym_3844.aux_decl_926 φ h x) = aux_sym_2804 x := (aux_sym_6440.aux_le_lem_396 _ _ _ x x).2
theorem aux_sym_1736 (x y) : aux_sym_3844.aux_decl_926 φ h (x ⊞₂ y) = aux_sym_3844.aux_decl_926 φ h x ⊞₂ aux_sym_3844.aux_decl_926 φ h y := aux_sym_3844.aux_sym_1736 φ h x y
theorem aux_sym_10195 (t : ℝ≥0) (x) : aux_sym_3844.aux_decl_926 φ h (t • x) = t • aux_sym_3844.aux_decl_926 φ h x := aux_sym_6440.eq_of_nnreal_lem_495 _ _ _ t x
theorem aux_eq_zero_lem_1355 : aux_sym_3844.aux_decl_926 φ h 0 = 0 := aux_sym_3844.aux_eq_zero_lem_1355 φ h
theorem aux_eq_lem_761 (x) : (aux_sym_3844.aux_decl_926 φ h x).aux_sym_181 = x.aux_sym_181 := aux_sym_3844.aux_eq_lem_761 φ h x
theorem aux_eq_lem_13055 (S) : aux_sym_3844.aux_decl_926 φ h (aux_sym_6440.aux_sym_294 S) = aux_sym_6440.aux_sym_294 (φ.app Unit S) := aux_sym_6440.aux_eq_lem_1166 _ _ _ S
theorem aux_eq_lem_10418 (A x) : aux_sym_3844.aux_decl_926 φ h (aux_sym_6440.aux_decl_133 A x) = aux_sym_6440.aux_decl_133 A (aux_sym_3844.aux_decl_926 φ h x) :=
  aux_sym_6440.eq_of_nnreal_lem_240 _ _ _ A x
theorem aux_lem_8935 {x y} : aux_sym_6440.aux_sym_9799 (aux_sym_3844.aux_decl_926 φ h x) (aux_sym_3844.aux_decl_926 φ h y) ↔ aux_sym_6440.aux_sym_9799 x y := aux_sym_3844.aux_iff_lem_1520 φ h
theorem aux_lem_13510 {x y z} :
    aux_sym_6440.AuxNs5301 (aux_sym_3844.aux_decl_926 φ h x) (aux_sym_3844.aux_decl_926 φ h y) (aux_sym_3844.aux_decl_926 φ h z) ↔ aux_sym_6440.AuxNs5301 x y z := by
  refine forall_congr' fun t => ?_
  rw [aux_sym_6440.AuxNs6352, aux_sym_6440.AuxNs6352, aux_sym_3844.aux_eq_lem_13902, ← aux_eq_lem_13055 φ h, aux_eq_lem_5471, aux_eq_lem_5471]
end h_step_32092
section h_step_21991
variable (d : aux_sym_3844.AuxStruct334 M N)
theorem aux_le_lem_5466 (x y) : aux_sym_6129 x y ≤ aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 y) := (aux_sym_6440.aux_le_lem_396 _ _ _ x y).1
theorem aux_eq_lem_5348 (x) : aux_sym_2804 (d.aux_sym_4638 x) = aux_sym_2804 x := (aux_sym_6440.aux_le_lem_396 _ _ _ x x).2
theorem aux_lem_23895 : LipschitzWith 1 d.aux_sym_4638 := aux_sym_6440.aux_lem_22837 _ (d.aux_sym_6370 Unit) (d.aux_sym_6579 Unit)
theorem eq_of_nnreal_lem_454 (t : ℝ≥0) (x) : d.aux_sym_4638 (t • x) = t • d.aux_sym_4638 x := aux_sym_6440.eq_of_nnreal_lem_495 _ _ _ t x
theorem aux_eq_lem_5575 (x) : (d.aux_sym_4638 x).aux_sym_181 = x.aux_sym_181 := aux_sym_6440.aux_eq_lem_4859 _ _ _ x
theorem aux_eq_lem_8936 (x) : (d.aux_sym_4638 x).aux_decl_3 = x.aux_decl_3 := aux_sym_6440.aux_eq_lem_5424 _ _ _ x
theorem aux_eq_lem_12456 {x y} (h : aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 y) ≤ aux_sym_6129 x y) : d.aux_sym_4638 (x ⊞₂ y) = d.aux_sym_4638 x ⊞₂ d.aux_sym_4638 y :=
  aux_sym_6440.aux_eq_lem_12610 _ _ _ x y (h.antisymm (aux_le_lem_5466 d x y))
theorem aux_lem_12181 {x y} (h : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 x) (d.aux_sym_4638 y)) : aux_sym_6440.aux_sym_9799 x y := by
  obtain ⟨hn, hi, -⟩ := dist_eq_lem_16 h
  rw [aux_eq_lem_5348, aux_eq_lem_5348] at hn
  rw [aux_eq_lem_5348] at hi
  exact aux_eq_zero_lem_249 hn (hi ▸ aux_le_lem_5466 d x y)
theorem aux_eq_lem_854 {x x' z} (h : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 x) (d.aux_sym_4638 x')) (hz : aux_sym_6440.AuxNs5301 x x' z) :
    aux_sym_6440.AuxNs5301 (d.aux_sym_4638 x) (d.aux_sym_4638 x') (d.aux_sym_4638 z) ∧ aux_sym_6129 (d.aux_sym_4638 z) (d.aux_sym_4638 x) = aux_sym_6129 z x ∧
      aux_sym_6129 (d.aux_sym_4638 z) (d.aux_sym_4638 x') = aux_sym_6129 z x' := by
  have h₀ := ((aux_lem_12181 d h).aux_sym_6701 z).1 hz
  have h₁ := h.aux_le_lem_6218 (d.aux_sym_4638 z)
  have h₂ := aux_le_lem_5466 d z x
  have h₃ := aux_le_lem_5466 d z x'
  exact ⟨(h.aux_sym_6701 _).2 (by linarith), by linarith, by linarith⟩
end h_step_21991
theorem aux_lem_12258 {L : Type*} [aux_sym_7861 L] {x x' n n' : aux_sym_6440 L} (hx : aux_sym_6440.aux_sym_9799 x x') (hn : aux_sym_6440.aux_sym_9799 n n')
    (h : aux_sym_6440.AuxNs5301 n n' x) (h' : aux_sym_6440.AuxNs5301 n n' x') : aux_sym_6440.AuxNs5301 x x' n ∧ aux_sym_6440.AuxNs5301 x x' n' := by
  have h₁ := (hn.aux_sym_6701 x).1 h
  have h₂ := (hn.aux_sym_6701 x').1 h'
  have h₃ := hx.aux_le_lem_6218 n
  have h₄ := hx.aux_le_lem_6218 n'
  rw [aux_sym_876 x, aux_sym_876 x] at h₁
  rw [aux_sym_876 x', aux_sym_876 x'] at h₂
  exact ⟨(hx.aux_sym_6701 n).2 (by linarith), (hx.aux_sym_6701 n').2 (by linarith)⟩

structure AuxNs12 (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  M : aux_sym_3844.{0} K
  a : AuxStruct247 G M
  one : M.aux_sym_127 = 1
@[reducible] def AuxNs12.aux_sym_81 (O : AuxNs12 K G) (ρ : G' →* G) : AuxNs12 K G' := ⟨O.M, O.a.comp ρ, O.one⟩
structure AuxNs3481 (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  src : AuxNs12 K G
  tgt : AuxNs12 K G
  d : AuxNs1852 src.a tgt.a
@[reducible] def AuxNs3481.aux_sym_81 (S : AuxNs3481 K G) (ρ : G' →* G) : AuxNs3481 K G' := ⟨S.src.aux_sym_81 ρ, S.tgt.aux_sym_81 ρ, S.d.aux_sym_81 ρ⟩
@[reducible] def AuxNs12.aux_sym_8607 (O : AuxNs12 K G) : AuxNs3481 K G := ⟨O, O, (AuxNs651.aux_sym_169 O.a).aux_sym_10573⟩
structure Ext (S T : AuxNs3481 K G) where
  i : AuxNs651 S.src.a T.src.a
  i' : AuxNs651 S.tgt.a T.tgt.a
  comm : ∀ x, T.d.aux_sym_4638 (i.aux_sym_4638 x) = i'.aux_sym_4638 (S.d.aux_sym_4638 x)
def Ext.aux_sym_169 (S : AuxNs3481 K G) : Ext S S := ⟨AuxNs651.aux_sym_169 _, AuxNs651.aux_sym_169 _, fun _ => rfl⟩
def Ext.trans {S T U : AuxNs3481 K G} (E : Ext S T) (E' : Ext T U) : Ext S U :=
  ⟨E.i.trans E'.i, E.i'.trans E'.i', fun x => by simp [E'.comm, E.comm]⟩
def Ext.aux_sym_81 {S T : AuxNs3481 K G} (E : Ext S T) (ρ : G' →* G) : Ext (S.aux_sym_81 ρ) (T.aux_sym_81 ρ) :=
  ⟨E.i.aux_sym_81 ρ, E.i'.aux_sym_81 ρ, E.comm⟩
def AuxNs37 (a : AuxStruct247 G M) : Prop :=
  ∀ u : M.F, (∀ g, a.aux_sym_4638 g u = u) → ∃ (N : aux_sym_3844.{0} K) (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := N) (φ.app ι A) = aux_sym_3844.aux_sym_6360 A) (u' : N.F),
    aux_sym_6440.aux_sym_9799 (aux_sym_3844.aux_decl_926 φ (h Unit) u) u' ∧ ∀ x, aux_sym_6440.AuxNs5301 (aux_sym_3844.aux_decl_926 φ (h Unit) u) u' (aux_sym_3844.aux_decl_926 φ (h Unit) x)

end aux_sym_4249.aux_sym_1256
