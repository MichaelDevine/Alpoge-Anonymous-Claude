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
    aux_sym_47 W (s * t) x = aux_sym_47 W s (aux_sym_47 W t x) := aux_sym_4249.aux_sym_10662 s t x

theorem aux_sym_324 [Fintype ι] [DecidableEq ι] (x : ι → W) : aux_sym_47 W (1 : Matrix ι ι R) x = x := aux_sym_4249.aux_sym_324 x

theorem aux_eq_lem_4112 [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : aux_sym_47 W (s + t) x = aux_sym_47 W s x + aux_sym_47 W t x := aux_sym_4249.aux_eq_lem_4112 s t x

theorem aux_sym_2933 [Fintype ι] (x : ι → W) : aux_sym_47 W (0 : Matrix κ ι R) x = 0 := aux_sym_4249.aux_sym_2933 x

end AuxStruct247

def aux_sym_3018 {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

theorem matrix_eq_lem_45 {R ι κ : Type} [CommRing R] [Fintype ι] (t : Matrix κ ι R) (v : ι → R) :
    t * aux_sym_3018 v = aux_sym_3018 (t.mulVec v) := by ext i j; simp [aux_sym_3018, Matrix.mul_apply, Matrix.mulVec, dotProduct]

section Sub
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem aux_eq_lem_3783 {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem aux_iff_lem_4 {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x := Submodule.mem_sup
theorem iff_of_matrix_lem {t : Matrix κ ι R} {B : M.Sub κ} {x : ι → M.W} :
    x ∈ (B.aux_sym_254 t).1 ↔ aux_sym_47 M.W t x ∈ B.1 := Iff.rfl
theorem aux_lem_614 {U : M.Sub Unit} {x : ι → M.W} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ => x i) ∈ U.1 := AuxStruct26.Sub.aux_lem_614

theorem aux_eq_lem_183 : (⊤ : M.Sub Unit).pow ι = ⊤ := AuxStruct26.Sub.aux_eq_lem_10144

theorem aux_eq_lem_195 (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) := AuxStruct26.Sub.aux_eq_lem_195 s t A

theorem aux_lem_78 [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := AuxStruct26.Sub.aux_lem_78 A

theorem aux_lem_27450 [DecidableEq ι] (A : M.Sub ι) : A.aux_sym_254 (1 : Matrix ι ι R) = A := AuxStruct26.Sub.aux_lem_27450 A

theorem eq_of_matrix_lem_10 (t : Matrix κ ι R) : (⊤ : M.Sub κ).aux_sym_254 t = ⊤ := AuxStruct26.Sub.eq_of_matrix_lem_10 t

theorem mem_of_matrix_lem_30 {U : M.Sub Unit} (t : Matrix κ ι R) {x : ι → M.W} (hx : x ∈ (U.pow ι).1) :
    aux_sym_47 M.W t x ∈ (U.pow κ).1 := by
  rw [AuxStruct26.Sub.aux_lem_614] at hx ⊢
  intro k
  have e : (fun _ : Unit => aux_sym_47 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by funext u; simp [aux_sym_4249.aux_sym_9294, Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)

theorem aux_iff_lem_912 {U : M.Sub Unit} {x : Unit → M.W} : x ∈ (U.pow Unit).1 ↔ x ∈ U.1 := by rw [AuxStruct26.Sub.aux_lem_614]; exact ⟨fun hx => hx (), fun hx _ => hx⟩

theorem aux_mem_lem_1309 {U : M.Sub Unit} (v : ι → R) {x : Unit → M.W} (hx : x ∈ U.1) :
    aux_sym_47 M.W (aux_sym_3018 v) x ∈ (U.pow ι).1 := mem_of_matrix_lem_30 (aux_sym_3018 v) (aux_iff_lem_912.2 hx)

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
    AuxStruct11 (s.map f) (r.map f) (fun i => f (c i)) (d.map f) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, h.aux_sym_4787, Matrix.map_one _ f.map_zero f.map_one]
  · change s.map f * (aux_sym_3018 c).map f = 0
    rw [← Matrix.map_mul, h.aux_sym_1057, Matrix.map_zero _ f.map_zero]
  · change r.map f * s.map f + (aux_sym_3018 c).map f * d.map f = 1
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ f.map_add, h.aux_sym_545,
      Matrix.map_one _ f.map_zero f.map_one]

theorem aux_eq_lem_6612 (h : AuxStruct11 s r c d) (y : κ → M.W) : aux_sym_47 M.W s (aux_sym_47 M.W r y) = y := by rw [← aux_sym_4249.aux_sym_10662, h.aux_sym_4787, aux_sym_4249.aux_sym_324]

theorem aux_eq_zero_lem_281 (h : AuxStruct11 s r c d) (z : Unit → M.W) : aux_sym_47 M.W s (aux_sym_47 M.W (aux_sym_3018 c) z) = 0 := by rw [← aux_sym_4249.aux_sym_10662, h.aux_sym_1057, aux_sym_4249.aux_sym_2933]

theorem aux_eq_lem_8554 (h : AuxStruct11 s r c d) {x : ι → M.W} (hx : aux_sym_47 M.W s x = 0) :
    aux_sym_47 M.W (aux_sym_3018 c) (aux_sym_47 M.W d x) = x := by
  have e := congrArg (fun t : Matrix ι ι R => aux_sym_47 M.W t x) h.aux_sym_545
  simpa only [aux_sym_4249.aux_eq_lem_4112, aux_sym_4249.aux_sym_10662, aux_sym_4249.aux_sym_324, hx, map_zero, zero_add] using e

variable (U : M.Sub Unit)

theorem aux_eq_lem_36 (h : AuxStruct11 s r c d) {Y : M.Sub κ} (hY : Y ≤ U.pow κ) : (U.pow ι ⊓ Y.aux_sym_254 s).map s = Y := by
  rw [AuxStruct26.Sub.eq_of_matrix_lem_378]
  exact inf_eq_right.2 fun y hy => ⟨aux_sym_47 M.W r y, mem_of_matrix_lem_30 r (hY hy), h.aux_eq_lem_6612 y⟩

theorem matrix_eq_lem_216 (h : AuxStruct11 s r c d) (B : M.Sub κ) (u : κ → R) :
    U.pow ι ⊓ (B ⊔ U.aux_sym_139 u).aux_sym_254 s = (U.pow ι ⊓ B.aux_sym_254 s) ⊔ U.aux_sym_139 (r.mulVec u) := by
  have aux_sym_6589 : ∀ (v : ι → R) (w : M.W), (fun i => v i • w) = aux_sym_47 M.W (aux_sym_3018 v) (fun _ : Unit => w) := by intro v w; funext i; simp [aux_sym_4249.aux_sym_9294, aux_sym_3018]
  have hs : ∀ w : M.W, aux_sym_47 M.W s (fun i => r.mulVec u i • w) = fun k => u k • w := by
    intro w
    have hu : (fun k => u k • w) = aux_sym_47 M.W (aux_sym_3018 u) (fun _ : Unit => w) := by funext k; simp [aux_sym_4249.aux_sym_9294, aux_sym_3018]
    rw [aux_sym_6589 (r.mulVec u) w, hu, ← aux_sym_4249.aux_sym_10662, matrix_eq_lem_45, Matrix.mulVec_mulVec, h.aux_sym_4787, Matrix.one_mulVec]
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (U.pow ι).1 ⊓ ((B ⊔ U.aux_sym_139 u).aux_sym_254 s).1 := hx
    obtain ⟨hxU, hxs⟩ := Submodule.mem_inf.1 hx'
    obtain ⟨b, hb, z, hz, hbz⟩ := Submodule.mem_sup.1 (AuxStruct26.Sub.iff_of_matrix_lem.1 hxs)
    obtain ⟨w, hw, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_2056.1 hz
    have hcol : (fun i => r.mulVec u i • w) ∈ (U.pow ι).1 := by
      rw [aux_sym_6589]
      exact aux_mem_lem_1309 _ hw
    refine Submodule.mem_sup.2 ⟨x - fun i => r.mulVec u i • w, ?_, _, AuxStruct26.Sub.aux_iff_lem_2056.2 ⟨w, hw, rfl⟩, sub_add_cancel _ _⟩
    refine Submodule.mem_inf.2 ⟨sub_mem hxU hcol, ?_⟩
    show aux_sym_47 M.W s (x - fun i => r.mulVec u i • w) ∈ B.1
    rw [map_sub, hs, ← hbz, add_sub_cancel_right]
    exact hb
  · refine sup_le (inf_le_inf_left _ (AuxStruct26.Sub.aux_lem_427 s le_sup_left)) ?_
    intro x hx
    obtain ⟨w, hw, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_2056.1 hx
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · rw [aux_sym_6589]
      exact aux_mem_lem_1309 _ hw
    · show aux_sym_47 M.W s (fun i => r.mulVec u i • w) ∈ (B ⊔ U.aux_sym_139 u).1
      rw [hs]
      exact Submodule.mem_sup_right (AuxStruct26.Sub.aux_iff_lem_2056.2 ⟨w, hw, rfl⟩)

theorem aux_eq_lem_126 (h : AuxStruct11 s r c d) {Z : M.Sub ι} (aux_sym_5944 : Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).aux_sym_254 s = Z ⊔ U.aux_sym_139 c := by
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (U.pow ι).1 ⊓ ((Z.map s).aux_sym_254 s).1 := hx
    obtain ⟨hxU, hxs⟩ := Submodule.mem_inf.1 hx'
    obtain ⟨z, hz, hzx⟩ := AuxStruct26.Sub.aux_sym_206.1 (AuxStruct26.Sub.iff_of_matrix_lem.1 hxs)
    have h_step_25586 : z ∈ (U.pow ι).1 := aux_sym_5944 hz
    have hk : aux_sym_47 M.W s (x - z) = 0 := by rw [map_sub, hzx, sub_self]
    have hd : aux_sym_47 M.W d (x - z) ∈ U.1 := aux_iff_lem_912.1 (mem_of_matrix_lem_30 d (sub_mem hxU h_step_25586))
    have hcol : x - z ∈ (U.aux_sym_139 c).1 := ⟨_, hd, h.aux_eq_lem_8554 hk⟩
    exact Submodule.mem_sup.2 ⟨z, hz, x - z, hcol, add_sub_cancel _ _⟩
  · refine sup_le (le_inf aux_sym_5944 (AuxStruct26.Sub.iff_of_matrix_lem_7.1 le_rfl)) ?_
    intro x hx
    obtain ⟨w, hw, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hx
    refine Submodule.mem_inf.2 ⟨aux_mem_lem_1309 c hw, ?_⟩
    show aux_sym_47 M.W s (aux_sym_47 M.W (aux_sym_3018 c) w) ∈ (Z.map s).1
    rw [h.aux_eq_zero_lem_281]
    exact zero_mem _

end AuxStruct11

section Rel
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem aux_lem_10659 (M : AuxStruct318.{u} R) (A B : M.toAuxStruct26.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have e := M.rel_map (1 : Matrix ι ι R) A B
  rwa [AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_27450] at e

theorem AuxStruct11.aux_eq_lem_16132 (h : AuxStruct11 s r c d) (M : AuxStruct318.{u} R) (U : M.toAuxStruct26.Sub Unit) {Y : M.toAuxStruct26.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.toAuxStruct26.Sub κ) :
    M.rel (U.pow ι ⊓ Y.aux_sym_254 s) (U.pow ι ⊓ B.aux_sym_254 s) = M.rel Y B := by
  have hP : U.pow ι ⊓ Y.aux_sym_254 s ≤ U.pow ι := inf_le_left
  calc M.rel (U.pow ι ⊓ Y.aux_sym_254 s) (U.pow ι ⊓ B.aux_sym_254 s)
      = M.rel (U.pow ι ⊓ Y.aux_sym_254 s) ((U.pow ι ⊓ Y.aux_sym_254 s) ⊓ (U.pow ι ⊓ B.aux_sym_254 s)) :=
        (M.fld_2898 _ _).symm
    _ = M.rel (U.pow ι ⊓ Y.aux_sym_254 s) ((U.pow ι ⊓ Y.aux_sym_254 s) ⊓ B.aux_sym_254 s) := by
        rw [← inf_assoc, inf_eq_left.2 hP]
    _ = M.rel (U.pow ι ⊓ Y.aux_sym_254 s) (B.aux_sym_254 s) := M.fld_2898 _ _
    _ = M.rel ((U.pow ι ⊓ Y.aux_sym_254 s).map s ⊔ B) B := (M.rel_map s _ _).symm
    _ = M.rel Y B := by rw [h.aux_eq_lem_36 U hY, aux_lem_10659]

theorem AuxStruct11.aux_lem_4361 (h : AuxStruct11 s r c d) (M : aux_sym_3844.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : aux_sym_3844.aux_sym_6360 (M := M) (T.aux_sym_254 s) = aux_sym_3844.aux_sym_6360 T + M.aux_sym_127 := by
  have hsurj : (⊤ : M.Sub ι).map s = ⊤ := by
    have e := h.aux_eq_lem_36 (⊤ : M.Sub Unit) (Y := ⊤) (by simp)
    rwa [aux_eq_lem_183, eq_of_matrix_lem_10, inf_top_eq] at e
  have aux_sym_5181 : aux_sym_3844.aux_sym_6360 (M := M) ((⊥ : M.Sub κ).aux_sym_254 s) = M.aux_sym_127 := by
    have e := aux_sym_3844.eq_of_matrix_lem_354 (M := M) s (⊤ : M.Sub ι)
    rw [hsurj, top_inf_eq, aux_sym_3844.aux_eq_lem_930, aux_sym_3844.aux_eq_lem_930, hc] at e
    push_cast at e
    linear_combination -e
  have e := aux_sym_3844.eq_of_matrix_lem_354 (M := M) s (T.aux_sym_254 s)
  rw [AuxStruct26.Sub.aux_eq_lem_36, hsurj, top_inf_eq, inf_eq_right.2 (AuxStruct26.Sub.aux_lem_427 s bot_le), aux_sym_5181] at e
  exact e

end Rel

end AuxNs1625
end aux_sym_4249
