module

public import Proofs.Measure.MeasureMatrixSubmoduleDefs2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u
set_option linter.unusedSectionVars false

namespace AuxStruct26
variable {R : Type} [CommRing R] {M N P : AuxStruct26.{u} R} {ι κ μ J : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]

namespace Sub
omit [Fintype ι] in
@[ext] theorem ext {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem aux_iff_lem_16 {A B : M.Sub ι} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl
@[simp] theorem aux_eq_lem_33 (A B : M.Sub ι) : (A ⊓ B).1 = A.1 ⊓ B.1 := rfl
@[simp] theorem aux_eq_lem_241 (A B : M.Sub ι) : (A ⊔ B).1 = A.1 ⊔ B.1 := rfl
@[simp] theorem aux_eq_lem_252 : (⊤ : M.Sub ι).1 = ⊤ := rfl
@[simp] theorem aux_eq_lem_65 : (⊥ : M.Sub ι).1 = ⊥ := rfl
@[simp] theorem eq_of_matrix_lem_4 (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).1 = A.1.map (aux_sym_47 M.W t) := rfl
@[simp] theorem comap_eq_of_matrix_lem_3 (t : Matrix κ ι R) (B : M.Sub κ) : (B.aux_sym_254 t).1 = B.1.comap (aux_sym_47 M.W t) := rfl
theorem aux_sym_206 {t : Matrix κ ι R} {A : M.Sub ι} {y} : y ∈ (A.map t).1 ↔ ∃ x ∈ A.1, aux_sym_47 M.W t x = y := Iff.rfl
theorem iff_of_matrix_lem {t : Matrix κ ι R} {B : M.Sub κ} {x} : x ∈ (B.aux_sym_254 t).1 ↔ aux_sym_47 M.W t x ∈ B.1 := Iff.rfl
theorem aux_iff_lem_1132 {A : M.Sub ι} {B : M.Sub κ} {x} :
    x ∈ (A.aux_sym_6126 B).1 ↔ (fun i => x (.inl i)) ∈ A.1 ∧ (fun k => x (.inr k)) ∈ B.1 := Iff.rfl
theorem aux_sym_46 {A : J → M.Sub ι} {x} : x ∈ (Sub.aux_decl_151 A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 :=
  Submodule.mem_iInf _
theorem aux_lem_614 {U : M.Sub Unit} {x} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ : Unit => x i) ∈ U.1 :=
  Submodule.mem_iInf _
theorem aux_iff_lem_2056 {v : ι → R} {U : M.Sub Unit} {x} :
    x ∈ (U.aux_sym_139 v).1 ↔ ∃ w : M.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun i => by simp [aux_sym_9294]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, funext fun i => by simp [aux_sym_9294]⟩
instance : IsModularLattice (M.Sub ι) := ⟨fun {x} y {z} h => sup_inf_le_assoc_of_le (x := x.1) y.1 (z := z.1) h⟩
theorem eq_of_finset_lem_355 (s : Finset J) (A : J → M.Sub ι) : (s.sup A).1 = s.sup fun j => (A j).1 :=
  Finset.apply_sup_eq_sup_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl
theorem eq_of_finset_lem_127 (s : Finset J) (A : J → M.Sub ι) : (s.inf A).1 = s.inf fun j => (A j).1 :=
  Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl

theorem of_matrix_lem (t : Matrix κ ι R) : GaloisConnection (Sub.map (M := M) t) (Sub.aux_sym_254 t) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem iff_of_matrix_lem_7 {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} : A.map t ≤ B ↔ A ≤ B.aux_sym_254 t :=
  of_matrix_lem t A B
theorem aux_lem_91 (t : Matrix κ ι R) {A B : M.Sub ι} (h : A ≤ B) : A.map t ≤ B.map t :=
  (of_matrix_lem t).monotone_l h
theorem aux_lem_427 (t : Matrix κ ι R) {A B : M.Sub κ} (h : A ≤ B) : A.aux_sym_254 t ≤ B.aux_sym_254 t :=
  (of_matrix_lem t).monotone_u h
theorem of_matrix_lem_4 (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊔ B).map t = A.map t ⊔ B.map t := (of_matrix_lem t).l_sup
theorem eq_of_matrix_lem_9 (t : Matrix κ ι R) (A B : M.Sub κ) : (A ⊓ B).aux_sym_254 t = A.aux_sym_254 t ⊓ B.aux_sym_254 t :=
  (of_matrix_lem t).u_inf
@[simp] theorem eq_of_matrix_lem_14 (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ := (of_matrix_lem t).l_bot
@[simp] theorem eq_of_matrix_lem_10 (t : Matrix κ ι R) : (⊤ : M.Sub κ).aux_sym_254 t = ⊤ := (of_matrix_lem t).u_top
theorem aux_eq_lem_195 (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) :=
  Subtype.ext <| by simp [aux_eq_lem_2185, Submodule.map_comp]
theorem aux_eq_lem_255 (s : Matrix μ κ R) (t : Matrix κ ι R) (C : M.Sub μ) : (C.aux_sym_254 s).aux_sym_254 t = C.aux_sym_254 (s * t) :=
  Subtype.ext <| by simp [aux_eq_lem_2185, Submodule.comap_comp]
@[simp] theorem aux_lem_78 [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem aux_lem_27450 [DecidableEq ι] (A : M.Sub ι) : A.aux_sym_254 (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem matrix_eq_lem_244 (A : M.Sub ι) : A.map (0 : Matrix κ ι R) = ⊥ := Subtype.ext <| by simp
@[simp] theorem matrix_eq_lem (B : M.Sub κ) : B.aux_sym_254 (0 : Matrix κ ι R) = ⊤ := Subtype.ext <| by simp
theorem eq_of_matrix_lem_378 (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) : (A ⊓ B.aux_sym_254 t).map t = A.map t ⊓ B :=
  Subtype.ext Submodule.map_inf_eq_map_inf_comap.symm
theorem aux_eq_lem_36 (t : Matrix κ ι R) (B : M.Sub κ) : (B.aux_sym_254 t).map t = (⊤ : M.Sub ι).map t ⊓ B := by
  rw [← eq_of_matrix_lem_378, top_inf_eq]
theorem aux_eq_lem_126 (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).aux_sym_254 t = A ⊔ (⊥ : M.Sub κ).aux_sym_254 t :=
  Subtype.ext (Submodule.comap_map_eq _ _)
theorem eq_of_matrix_lem_882 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (h' : s * t = 1) (A : M.Sub ι) : A.map t = A.aux_sym_254 s := by
  refine le_antisymm (iff_of_matrix_lem_7.2 ?_) ?_
  · rw [aux_eq_lem_255, h', aux_lem_27450]
  · intro y hy
    exact ⟨_, hy, by rw [aux_sym_2966, h, aux_sym_324]⟩
theorem aux_iff_lem_777 {f : κ → ι} {B : M.Sub κ} {x} : x ∈ (B.aux_sym_254 (aux_sym_10991 R f)).1 ↔ x ∘ f ∈ B.1 := by
  rw [iff_of_matrix_lem, aux_eq_lem_8387]
theorem aux_iff_lem_1537 {f : κ → ι} {A : M.Sub ι} {y} : y ∈ (A.map (aux_sym_10991 R f)).1 ↔ ∃ x ∈ A.1, x ∘ f = y := by
  simp only [aux_sym_206, aux_eq_lem_8387]
theorem aux_eq_lem_12568 (A : M.Sub ι) (B : M.Sub κ) : A.aux_sym_6126 B = A.aux_sym_254 (aux_sym_10991 R Sum.inl) ⊓ B.aux_sym_254 (aux_sym_10991 R Sum.inr) :=
  Sub.ext fun _ => aux_iff_lem_1132.trans (and_congr aux_iff_lem_777.symm aux_iff_lem_777.symm)
theorem aux_eq_lem_78 (A : J → M.Sub ι) : Sub.aux_decl_151 A = Finset.univ.inf fun j => (A j).aux_sym_254 (aux_sym_10991 R fun i => (i, j)) :=
  Sub.ext fun x => by
    simp only [aux_sym_46, eq_of_finset_lem_127, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, aux_iff_lem_777]
    rfl
theorem aux_lem_486 (U : M.Sub Unit) : U.pow ι = Finset.univ.inf fun i => U.aux_sym_254 (aux_sym_10991 R fun _ : Unit => i) :=
  Sub.ext fun x => by
    simp only [aux_lem_614, eq_of_finset_lem_127, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, aux_iff_lem_777]
    rfl
theorem aux_le_lem_2000 {A A' : M.Sub ι} {B B' : M.Sub κ} (h : A ≤ A') (h' : B ≤ B') : A.aux_sym_6126 B ≤ A'.aux_sym_6126 B' :=
  fun _ hx => ⟨h hx.1, h' hx.2⟩
theorem aux_le_lem_84 {A B : J → M.Sub ι} (h : ∀ j, A j ≤ B j) : Sub.aux_decl_151 A ≤ Sub.aux_decl_151 B :=
  fun _ hx => aux_sym_46.2 fun j => h j (aux_sym_46.1 hx j)
theorem aux_lem_22845 {U V : M.Sub Unit} (h : U ≤ V) : U.pow ι ≤ V.pow ι :=
  fun _ hx => aux_lem_614.2 fun j => h (aux_lem_614.1 hx j)
theorem aux_lem_25864 (v : ι → R) {U V : M.Sub Unit} (h : U ≤ V) : U.aux_sym_139 v ≤ V.aux_sym_139 v := aux_lem_91 _ h
@[simp] theorem aux_eq_lem_15037 : (⊤ : M.Sub ι).aux_sym_6126 (⊤ : M.Sub κ) = ⊤ := by simp [aux_eq_lem_12568]
@[simp] theorem aux_eq_lem_347 : Sub.aux_decl_151 (fun _ : J => (⊤ : M.Sub ι)) = ⊤ := top_unique fun _ _ => aux_sym_46.2 fun _ => trivial
@[simp] theorem aux_eq_lem_10144 : (⊤ : M.Sub Unit).pow ι = ⊤ := top_unique fun _ _ => aux_lem_614.2 fun _ => trivial
@[simp] theorem aux_eq_lem_2298 : (⊥ : M.Sub ι).aux_sym_6126 (⊥ : M.Sub κ) = ⊥ := bot_unique fun x hx => by
  funext k; cases k with
  | inl i => exact congrFun (show x ∘ Sum.inl = 0 from hx.1) i
  | inr i => exact congrFun (show x ∘ Sum.inr = 0 from hx.2) i
@[simp] theorem aux_eq_lem_14133 : Sub.aux_decl_151 (fun _ : J => (⊥ : M.Sub ι)) = ⊥ := bot_unique fun x hx => by
  funext p; exact congrFun (show (fun i => x (i, p.2)) = 0 from aux_sym_46.1 hx p.2) p.1
@[simp] theorem aux_eq_lem_4696 : (⊥ : M.Sub Unit).pow ι = ⊥ := bot_unique fun x hx => by
  funext i; exact congrFun (show (fun _ : Unit => x i) = 0 from aux_lem_614.1 hx i) ()
theorem aux_eq_lem_6102 (A A' : M.Sub ι) (B B' : M.Sub κ) : A.aux_sym_6126 B ⊓ A'.aux_sym_6126 B' = (A ⊓ A').aux_sym_6126 (B ⊓ B') := by
  simp only [aux_eq_lem_12568, eq_of_matrix_lem_9]; ac_rfl
theorem aux_eq_lem_2226 (A B : J → M.Sub ι) : (Sub.aux_decl_151 fun j => A j ⊓ B j) = Sub.aux_decl_151 A ⊓ Sub.aux_decl_151 B :=
  Sub.ext fun x => by simp only [aux_eq_lem_33, Submodule.mem_inf, aux_sym_46, forall_and]
theorem aux_eq_lem_10547 (U V : M.Sub Unit) : (U ⊓ V).pow ι = U.pow ι ⊓ V.pow ι :=
  Sub.ext fun x => by simp only [aux_eq_lem_33, Submodule.mem_inf, aux_lem_614, forall_and]
theorem aux_eq_lem_14642 (A B : J → M.Sub ι) : (Sub.aux_decl_151 fun j => A j ⊔ B j) = Sub.aux_decl_151 A ⊔ Sub.aux_decl_151 B := by
  refine le_antisymm (fun x hx => ?_) (sup_le (aux_le_lem_84 fun _ => le_sup_left) (aux_le_lem_84 fun _ => le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (aux_sym_46.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2 p.1, aux_sym_46.2 ha, fun p => b p.2 p.1, aux_sym_46.2 hb,
    funext fun p => congrFun (e p.2) p.1⟩
theorem aux_eq_lem_14886 (U V : M.Sub Unit) : (U ⊔ V).pow ι = U.pow ι ⊔ V.pow ι := by
  refine le_antisymm (fun x hx => ?_) (sup_le (aux_lem_22845 le_sup_left) (aux_lem_22845 le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (aux_lem_614.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun i => a i (), aux_lem_614.2 ha, fun i => b i (), aux_lem_614.2 hb,
    funext fun i => congrFun (e i) ()⟩
theorem aux_eq_lem_4716 (A A' : M.Sub ι) (B B' : M.Sub κ) : (A ⊔ A').aux_sym_6126 (B ⊔ B') = A.aux_sym_6126 B ⊔ A'.aux_sym_6126 B' := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (aux_le_lem_2000 le_sup_left le_sup_left) (aux_le_lem_2000 le_sup_right le_sup_right))
  obtain ⟨a, ha, a', ha', e⟩ := Submodule.mem_sup.1 hx.1
  obtain ⟨b, hb, b', hb', e'⟩ := Submodule.mem_sup.1 hx.2
  refine Submodule.mem_sup.2 ⟨Sum.elim a b, ⟨ha, hb⟩, Sum.elim a' b', ⟨ha', hb'⟩, funext fun k => ?_⟩
  cases k with
  | inl i => exact congrFun e i
  | inr i => exact congrFun e' i
theorem matrix_eq_lem_286 (t : Matrix κ ι R) (v : ι → R) (U : M.Sub Unit) : (U.aux_sym_139 v).map t = U.aux_sym_139 (t.mulVec v) := by
  rw [aux_sym_139, aux_eq_lem_195]; rfl
end Sub

namespace Hom
@[ext] theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] A, φ.app ι A = ψ.app ι A) : φ = ψ := by
  cases φ; cases ψ
  congr
  funext ι _
  exact BoundedLatticeHom.ext (h ι)
protected def aux_decl_6 (M : AuxStruct26.{u} R) : M.Hom M := ⟨fun _ _ => BoundedLatticeHom.id _, fun _ _ => rfl, fun _ _ => rfl⟩
def comp (ψ : N.Hom P) (φ : M.Hom N) : M.Hom P where
  app ι _ := (ψ.app ι).comp (φ.app ι)
  aux_sym_2216 t A := by simp only [BoundedLatticeHom.comp_apply, φ.aux_sym_2216, ψ.aux_sym_2216]
  matrix_fld_24 t A := by simp only [BoundedLatticeHom.comp_apply, φ.matrix_fld_24, ψ.matrix_fld_24]
@[simp] theorem aux_sym_300 (A : M.Sub ι) : (Hom.aux_decl_6 M).app ι A = A := rfl
@[simp] theorem aux_sym_88 (ψ : N.Hom P) (φ : M.Hom N) (A : M.Sub ι) : (ψ.comp φ).app ι A = ψ.app ι (φ.app ι A) := rfl
variable (φ : M.Hom N)
@[simp] theorem aux_eq_lem_2067 (A B : M.Sub ι) : φ.app ι (A ⊓ B) = φ.app ι A ⊓ φ.app ι B := InfHomClass.map_inf _ A B
@[simp] theorem aux_sym_1511 (A B : M.Sub ι) : φ.app ι (A ⊔ B) = φ.app ι A ⊔ φ.app ι B := SupHomClass.map_sup _ A B
@[simp] theorem aux_eq_lem_15408 : φ.app ι ⊤ = ⊤ := (φ.app ι).map_top'
@[simp] theorem aux_sym_7875 : φ.app ι ⊥ = ⊥ := (φ.app ι).map_bot'
theorem eq_of_finset_lem_314 (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.sup A) = s.sup fun j => φ.app ι (A j) :=
  map_finset_sup _ s A
theorem eq_of_finset_lem_359 (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.inf A) = s.inf fun j => φ.app ι (A j) :=
  map_finset_inf _ s A
theorem mono {A B : M.Sub ι} (h : A ≤ B) : φ.app ι A ≤ φ.app ι B := OrderHomClass.mono _ h
theorem aux_eq_lem_1614 (A : M.Sub ι) (B : M.Sub κ) : φ.app _ (A.aux_sym_6126 B) = (φ.app ι A).aux_sym_6126 (φ.app κ B) := by
  simp only [Sub.aux_eq_lem_12568, aux_eq_lem_2067, φ.matrix_fld_24]
theorem aux_eq_lem_11568 (A : J → M.Sub ι) : φ.app _ (Sub.aux_decl_151 A) = Sub.aux_decl_151 fun j => φ.app ι (A j) := by
  simp only [Sub.aux_eq_lem_78, map_finset_inf, Function.comp_def, φ.matrix_fld_24]
theorem aux_eq_lem_1114 (U : M.Sub Unit) : φ.app ι (U.pow ι) = (φ.app Unit U).pow ι := by
  simp only [Sub.aux_lem_486, map_finset_inf, Function.comp_def, φ.matrix_fld_24]
theorem aux_eq_lem_5192 (v : ι → R) (U : M.Sub Unit) : φ.app ι (U.aux_sym_139 v) = (φ.app Unit U).aux_sym_139 v := φ.aux_sym_2216 _ U
theorem aux_sym_133 {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, AuxNs457 𝒱 Unit (φ.app Unit U))
    {A : M.Sub ι} (hA : AuxNs457 𝒰 ι A) : AuxNs457 𝒱 ι (φ.app ι A) := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [aux_sym_7875]; exact .bot _
  | inf _ _ a b => rw [aux_eq_lem_2067]; exact a.inf b
  | sup _ _ a b => rw [aux_sym_1511]; exact a.sup b
  | map t _ a => rw [φ.aux_sym_2216]; exact a.map t
  | comap t _ a => rw [φ.matrix_fld_24]; exact a.comap t
theorem aux_eq_lem_9532 {ψ : M.Hom N} {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U)
    {A : M.Sub ι} (hA : AuxNs457 𝒰 ι A) : φ.app ι A = ψ.app ι A := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [aux_sym_7875, aux_sym_7875]
  | inf _ _ a b => rw [aux_eq_lem_2067, aux_eq_lem_2067, a, b]
  | sup _ _ a b => rw [aux_sym_1511, aux_sym_1511, a, b]
  | map t _ a => rw [φ.aux_sym_2216, ψ.aux_sym_2216, a]
  | comap t _ a => rw [φ.matrix_fld_24, ψ.matrix_fld_24, a]
end Hom

namespace AuxNs457
variable {𝒰 : Set (M.Sub Unit)}
theorem top (ι : Type) [Fintype ι] : AuxNs457 𝒰 ι ⊤ := by
  simpa using (AuxNs457.bot (𝒰 := 𝒰) ι).comap (0 : Matrix ι ι R)
theorem of_finset_lem (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, AuxNs457 𝒰 ι (A j)) : AuxNs457 𝒰 ι (s.sup A) :=
  Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) h
theorem of_finset_lem_2 (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, AuxNs457 𝒰 ι (A j)) : AuxNs457 𝒰 ι (s.inf A) :=
  Finset.inf_induction (.top ι) (fun _ a _ b => a.inf b) h
theorem aux_sym_6126 {A : M.Sub ι} {B : M.Sub κ} (a : AuxNs457 𝒰 ι A) (b : AuxNs457 𝒰 κ B) : AuxNs457 𝒰 _ (A.aux_sym_6126 B) := by
  rw [Sub.aux_eq_lem_12568]; exact (a.comap _).inf (b.comap _)
theorem aux_decl_151 {A : J → M.Sub ι} (h : ∀ j, AuxNs457 𝒰 ι (A j)) : AuxNs457 𝒰 _ (Sub.aux_decl_151 A) := by
  rw [Sub.aux_eq_lem_78]; exact of_finset_lem_2 _ fun j _ => (h j).comap _
theorem mono {𝒱 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, AuxNs457 𝒱 Unit U) {A : M.Sub ι} (hA : AuxNs457 𝒰 ι A) : AuxNs457 𝒱 ι A :=
  (Hom.aux_decl_6 M).aux_sym_133 h hA
end AuxNs457

namespace AuxStruct247
variable {G : Type} [Group G] (a : AuxStruct247 G M)
@[simp] theorem aux_eq_lem_111 (g : G) (A : M.Sub ι) : (a.hom g⁻¹).app ι ((a.hom g).app ι A) = A := by
  rw [← a.mul, inv_mul_cancel, a.one]
@[simp] theorem aux_eq_lem_249 (g : G) (A : M.Sub ι) : (a.hom g).app ι ((a.hom g⁻¹).app ι A) = A := by
  rw [← a.mul, mul_inv_cancel, a.one]
def auxDef_201 (g : G) (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub ι where
  toFun := (a.hom g).app ι
  invFun := (a.hom g⁻¹).app ι
  left_inv := a.aux_eq_lem_111 g
  right_inv := a.aux_eq_lem_249 g
  map_rel_iff' := ⟨fun h => by simpa using (a.hom g⁻¹).mono h, (a.hom g).mono⟩
@[simp] theorem aux_eq_lem_3662 (g : G) (A : M.Sub ι) : a.auxDef_201 g ι A = (a.hom g).app ι A := rfl
def aux_sym_254 {H : Type} [Group H] (f : H →* G) : AuxStruct247 H M where
  hom h := a.hom (f h)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
end AuxStruct247
end AuxStruct26

end aux_sym_4249
