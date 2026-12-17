module

public import Proofs.General.AuxModule46

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs1625
universe u

section AuxStruct247
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ : Type}

theorem aux_sym_9294 [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : aux_sym_47 W t x k = ∑ i, t k i • x i := rfl

theorem aux_sym_10662 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    aux_sym_47 W (s * t) x = aux_sym_47 W s (aux_sym_47 W t x) := by
  funext m
  simp only [aux_sym_9294, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem aux_sym_324 [Fintype ι] [DecidableEq ι] (x : ι → W) : aux_sym_47 W (1 : Matrix ι ι R) x = x := by
  funext i
  simp [aux_sym_9294, Matrix.one_apply]

theorem aux_eq_lem_4112 [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : aux_sym_47 W (s + t) x = aux_sym_47 W s x + aux_sym_47 W t x := by
  funext k
  simp [aux_sym_9294, add_smul, Finset.sum_add_distrib]

theorem aux_sym_2933 [Fintype ι] (x : ι → W) : aux_sym_47 W (0 : Matrix κ ι R) x = 0 := by
  funext k
  simp [aux_sym_9294]

end AuxStruct247

def aux_sym_3018 {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

theorem matrix_eq_lem_45 {R ι κ : Type} [CommRing R] [Fintype ι] (t : Matrix κ ι R) (v : ι → R) :
    t * aux_sym_3018 v = aux_sym_3018 (t.mulVec v) := rfl

section Sub
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem aux_eq_lem_3783 {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem aux_iff_lem_4 {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x :=
  Submodule.mem_sup
theorem iff_of_matrix_lem {t : Matrix κ ι R} {B : M.Sub κ} {x : ι → M.W} :
    x ∈ (B.aux_sym_254 t).1 ↔ aux_sym_47 M.W t x ∈ B.1 := Iff.rfl
theorem aux_lem_614 {U : M.Sub Unit} {x : ι → M.W} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ => x i) ∈ U.1 := by
  simp only [AuxStruct26.Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

theorem aux_eq_lem_183 : (⊤ : M.Sub Unit).pow ι = ⊤ := top_le_iff.1 fun _ _ => aux_lem_614.2 fun _ => trivial

theorem aux_eq_lem_195 (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) := by
  refine aux_eq_lem_3783 fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, aux_sym_10662 s t x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (aux_sym_10662 s t x).symm⟩

theorem aux_lem_78 [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := by
  refine aux_eq_lem_3783 fun z => ⟨?_, fun hz => ⟨z, hz, aux_sym_324 z⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [aux_sym_324]

theorem aux_lem_27450 [DecidableEq ι] (A : M.Sub ι) : A.aux_sym_254 (1 : Matrix ι ι R) = A :=
  aux_eq_lem_3783 fun z => by rw [iff_of_matrix_lem, aux_sym_324]

theorem eq_of_matrix_lem_10 (t : Matrix κ ι R) : (⊤ : M.Sub κ).aux_sym_254 t = ⊤ := top_le_iff.1 fun _ _ => trivial

theorem mem_of_matrix_lem_30 {U : M.Sub Unit} (t : Matrix κ ι R) {x : ι → M.W} (hx : x ∈ (U.pow ι).1) :
    aux_sym_47 M.W t x ∈ (U.pow κ).1 := by
  refine aux_lem_614.2 fun k => ?_
  have : (fun _ : Unit => aux_sym_47 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext _
    simp [aux_sym_9294]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (aux_lem_614.1 hx i)

theorem aux_iff_lem_912 {U : M.Sub Unit} {x : Unit → M.W} : x ∈ (U.pow Unit).1 ↔ x ∈ U.1 :=
  aux_lem_614.trans ⟨fun h => h (), fun h _ => h⟩

theorem aux_mem_lem_1309 {U : M.Sub Unit} (v : ι → R) {x : Unit → M.W} (hx : x ∈ U.1) :
    aux_sym_47 M.W (aux_sym_3018 v) x ∈ (U.pow ι).1 := mem_of_matrix_lem_30 _ (aux_iff_lem_912.2 hx)

end Sub

structure AuxStruct11 {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Matrix κ ι R) (r : Matrix ι κ R) (c : ι → R) (d : Matrix Unit ι R) : Prop where
  aux_sym_4787 : s * r = 1
  aux_sym_1057 : s * aux_sym_3018 c = 0
  aux_sym_545 : r * s + aux_sym_3018 c * d = 1

namespace AuxStruct11
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem aux_decl_221 {R' : Type} [CommRing R'] (f : R →+* R') (h : AuxStruct11 s r c d) :
    AuxStruct11 (s.map f) (r.map f) (fun i => f (c i)) (d.map f) where
  aux_sym_4787 := by rw [← Matrix.map_mul, h.aux_sym_4787, Matrix.map_one _ f.map_zero f.map_one]
  aux_sym_1057 := by
    have : aux_sym_3018 (fun i => f (c i)) = (aux_sym_3018 c).map f := rfl
    rw [this, ← Matrix.map_mul, h.aux_sym_1057, Matrix.map_zero _ f.map_zero]
  aux_sym_545 := by
    have : aux_sym_3018 (fun i => f (c i)) = (aux_sym_3018 c).map f := rfl
    rw [this, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ f.map_add, h.aux_sym_545,
      Matrix.map_one _ f.map_zero f.map_one]

theorem aux_eq_lem_6612 (h : AuxStruct11 s r c d) (y : κ → M.W) : aux_sym_47 M.W s (aux_sym_47 M.W r y) = y := by
  rw [← aux_sym_10662, h.aux_sym_4787, aux_sym_324]

theorem aux_eq_zero_lem_281 (h : AuxStruct11 s r c d) (z : Unit → M.W) : aux_sym_47 M.W s (aux_sym_47 M.W (aux_sym_3018 c) z) = 0 := by
  rw [← aux_sym_10662, h.aux_sym_1057, aux_sym_2933]

theorem aux_eq_lem_8554 (h : AuxStruct11 s r c d) {x : ι → M.W} (hx : aux_sym_47 M.W s x = 0) :
    aux_sym_47 M.W (aux_sym_3018 c) (aux_sym_47 M.W d x) = x := by
  have := aux_eq_lem_4112 (r * s) (aux_sym_3018 c * d) x
  rw [h.aux_sym_545, aux_sym_324, aux_sym_10662, aux_sym_10662, hx, map_zero, zero_add] at this
  exact this.symm

variable (U : M.Sub Unit)

theorem aux_eq_lem_36 (h : AuxStruct11 s r c d) {Y : M.Sub κ} (hY : Y ≤ U.pow κ) : (U.pow ι ⊓ Y.aux_sym_254 s).map s = Y := by
  refine aux_eq_lem_3783 fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · refine ⟨aux_sym_47 M.W r y, ⟨mem_of_matrix_lem_30 r (hY hy), ?_⟩, h.aux_eq_lem_6612 y⟩
    exact iff_of_matrix_lem.2 ((h.aux_eq_lem_6612 y).symm ▸ hy)

theorem matrix_eq_lem_216 (h : AuxStruct11 s r c d) (B : M.Sub κ) (u : κ → R) :
    U.pow ι ⊓ (B ⊔ U.aux_sym_139 u).aux_sym_254 s = (U.pow ι ⊓ B.aux_sym_254 s) ⊔ U.aux_sym_139 (r.mulVec u) := by
  have hs : ∀ z, aux_sym_47 M.W s (aux_sym_47 M.W (aux_sym_3018 (r.mulVec u)) z) = aux_sym_47 M.W (aux_sym_3018 u) z := fun z => by
    rw [← matrix_eq_lem_45, aux_sym_10662, h.aux_eq_lem_6612]
  refine aux_eq_lem_3783 fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨b, hb, _, ⟨z, hz, rfl⟩, hsum⟩ := aux_iff_lem_4.1 (iff_of_matrix_lem.1 hx')
    refine aux_iff_lem_4.2 ⟨x - aux_sym_47 M.W (aux_sym_3018 (r.mulVec u)) z, ⟨?_, ?_⟩, _, ⟨z, hz, rfl⟩, sub_add_cancel _ _⟩
    · exact Submodule.sub_mem _ hx (aux_mem_lem_1309 _ hz)
    · change aux_sym_47 M.W s _ ∈ B.1
      rw [map_sub, hs, ← hsum]
      exact (add_sub_cancel_right b _).symm ▸ hb
  · obtain ⟨y, ⟨hy, hy'⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := aux_iff_lem_4.1 hx
    refine ⟨Submodule.add_mem _ hy (aux_mem_lem_1309 _ hz), ?_⟩
    change aux_sym_47 M.W s _ ∈ (B ⊔ U.aux_sym_139 u).1
    rw [map_add]
    exact aux_iff_lem_4.2 ⟨_, hy', _, ⟨z, hz, (hs z).symm⟩, rfl⟩

theorem aux_eq_lem_126 (h : AuxStruct11 s r c d) {Z : M.Sub ι} (aux_sym_5944 : Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).aux_sym_254 s = Z ⊔ U.aux_sym_139 c := by
  refine aux_eq_lem_3783 fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, z, hz, aux_sym_2965⟩
    have aux_sym_5181 : aux_sym_47 M.W s (x - z) = 0 := by rw [map_sub, aux_sym_2965, sub_self]
    have hd : aux_sym_47 M.W d (x - z) ∈ U.1 := aux_iff_lem_912.1 (mem_of_matrix_lem_30 d (Submodule.sub_mem _ hx (aux_sym_5944 hz)))
    exact aux_iff_lem_4.2 ⟨z, hz, x - z, ⟨_, hd, h.aux_eq_lem_8554 aux_sym_5181⟩, add_sub_cancel _ _⟩
  · obtain ⟨z, hz, _, ⟨w, hw, rfl⟩, rfl⟩ := aux_iff_lem_4.1 hx
    refine ⟨Submodule.add_mem _ (aux_sym_5944 hz) (aux_mem_lem_1309 _ hw), z, hz, ?_⟩
    have := h.aux_eq_zero_lem_281 (M := M) w
    rw [map_add]
    exact (add_zero _).symm.trans (congrArg _ this.symm)

end AuxStruct11

section Rel
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem aux_lem_10659 (M : AuxStruct318.{u} R) (A B : M.toAuxStruct26.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  have := M.rel_map (1 : Matrix ι ι R) A B
  rwa [aux_lem_78, aux_lem_27450] at this

theorem AuxStruct11.aux_eq_lem_16132 (h : AuxStruct11 s r c d) (M : AuxStruct318.{u} R) (U : M.toAuxStruct26.Sub Unit) {Y : M.toAuxStruct26.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.toAuxStruct26.Sub κ) :
    M.rel (U.pow ι ⊓ Y.aux_sym_254 s) (U.pow ι ⊓ B.aux_sym_254 s) = M.rel Y B := by
  have h1 := M.rel_map s (U.pow ι ⊓ Y.aux_sym_254 s) B
  rw [h.aux_eq_lem_36 U hY, aux_lem_10659] at h1
  rw [h1, ← M.fld_2898, ← M.fld_2898 _ (B.aux_sym_254 s), ← inf_inf_distrib_left, inf_assoc]

theorem AuxStruct11.aux_lem_4361 (h : AuxStruct11 s r c d) (M : aux_sym_3844.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : aux_sym_3844.aux_sym_6360 (M := M) (T.aux_sym_254 s) = aux_sym_3844.aux_sym_6360 T + M.aux_sym_127 := by
  have key : ∀ T : M.Sub κ, aux_sym_3844.aux_sym_6360 (M := M) (T.aux_sym_254 s) =
      aux_sym_3844.aux_sym_6360 T + aux_sym_3844.aux_sym_6360 (M := M) (AuxStruct26.Sub.aux_sym_254 s (⊥ : M.Sub κ)) := fun T => by
    have aux_sym_5060 := h.aux_eq_lem_36 (⊤ : M.Sub Unit) (Y := T) (le_top.trans aux_eq_lem_183.ge)
    rw [aux_eq_lem_183, top_inf_eq] at aux_sym_5060
    have aux_sym_5181 : T.aux_sym_254 s ⊓ AuxStruct26.Sub.aux_sym_254 s ⊥ = AuxStruct26.Sub.aux_sym_254 s ⊥ :=
      inf_eq_right.2 fun x hx => (bot_le : ⊥ ≤ T) hx
    rw [aux_sym_3844.eq_of_matrix_lem_354 s (T.aux_sym_254 s), aux_sym_5060, aux_sym_5181]
  have htop := key ⊤
  rw [eq_of_matrix_lem_10, aux_sym_3844.aux_eq_lem_930, aux_sym_3844.aux_eq_lem_930, hc] at htop
  rw [key T]
  push_cast at htop
  linarith

end Rel

end AuxNs1625
end aux_sym_4249
