module

public import Proofs.Matrix.MatrixTendstoEventuallyLe8
public import Proofs.Convex.ConvexMatrixTendsto

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs113

variable {A B ι κ : Type} {F F' : Flat} {s G : ℝ}

theorem aux_eq_lem_5539 (p : AuxNs119) : aux_sym_4445 (aux_sym_4445 p) = p := by
  ext i
  fin_cases i <;> simp [aux_sym_4445]

theorem aux_eq_lem_4918 (t : ℝ) (p : AuxNs119) : aux_sym_4445 (t • p) = t • aux_sym_4445 p := by
  ext i
  fin_cases i <;> simp [aux_sym_4445]

theorem aux_eq_lem_236 (e : aux_sym_340 A) : e.aux_sym_159.aux_sym_159 = e :=
  congrArg (fun d => { e with d := d }) (funext fun l => aux_eq_lem_5539 (e.d l))

theorem aux_eq_lem_2470 (e : aux_sym_340 A) (t : ℝ) : (e.aux_sym_226 t).aux_sym_159 = e.aux_sym_159.aux_sym_226 t :=
  congrArg (fun d => { e.aux_sym_226 t with d := d }) (funext fun l => aux_eq_lem_4918 t (e.d l))

theorem aux_eq_lem_4558 (e : aux_sym_340 A) (f : aux_sym_340 B) : (e.mul f).aux_sym_159 = e.aux_sym_159.mul f.aux_sym_159 := by
  have hd : (e.mul f).aux_sym_159.d = (e.aux_sym_159.mul f.aux_sym_159).d := by
    funext l
    rcases l with l | l <;> rfl
  exact congrArg (fun d => { e.mul f with d := d }) hd

theorem aux_lem_32589 (e : aux_sym_340 A) : e.up 0 = e := congrArg (fun w => { e with aux_sym_6643 := w }) (add_zero e.aux_sym_6643)

theorem aux_lem_25646 (e : aux_sym_340 A) : e.Eqv e := ⟨aux_sym_340.aux_sym_7606.aux_sym_169 e, aux_sym_340.aux_sym_7606.aux_sym_169 e⟩

theorem aux_lem_5075 {e e' : aux_sym_340 A} (h : e.Eqv e') : e'.Eqv e := ⟨h.2, h.1⟩

theorem aux_lem_4045 {e e' e'' : aux_sym_340 A} (h : e.Eqv e') (h' : e'.Eqv e'') : e.Eqv e'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

theorem aux_lem_10157 {e e' : aux_sym_340 A} (h : e.Eqv e') (c : ℝ) : (e.up c).Eqv (e'.up c) := ⟨h.1.up le_rfl, h.2.up le_rfl⟩

theorem aux_lem_21322 {e e' : aux_sym_340 A} (h : e.Eqv e') : e.aux_sym_159.Eqv e'.aux_sym_159 := ⟨h.1.aux_sym_159, h.2.aux_sym_159⟩

theorem aux_lem_2003 {e e' : aux_sym_340 A} {f f' : aux_sym_340 B} (h : e.Eqv e') (h' : f.Eqv f') : (e.mul f).Eqv (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem aux_lem_8492 {e : aux_sym_340 A} (h : e.AuxNs5089) : e.aux_sym_159.AuxNs5089 := aux_lem_4045 (aux_lem_21322 h) aux_sym_340.aux_lem_32325

theorem aux_eq_lem_4100 (hG : 0 < G) {t t' u u' : aux_sym_340 A} (ht : t.Eqv t') (hu : u.Eqv u') :
    (aux_sym_352 s t u).ex F G = (aux_sym_352 s t' u').ex F G :=
  le_antisymm ((aux_lem_9262 ht.1 hu.1).aux_lem_7908 F hG) ((aux_lem_9262 ht.2 hu.2).aux_lem_7908 F hG)

theorem eq_of_matrix_lem_440 (hG : 0 < G) {b b' : κ → aux_sym_340 A} {a a' : ι → aux_sym_340 A} (hb : ∀ k, (b k).Eqv (b' k))
    (ha : ∀ i, (a i).Eqv (a' i)) (m : Matrix κ ι ℚ) : (aux_sym_5631 s b a m).ex F G = (aux_sym_5631 s b' a' m).ex F G :=
  le_antisymm ((of_matrix_lem_235 (fun k => (hb k).1) (fun i => (ha i).1) m).aux_lem_7908 F hG)
    ((of_matrix_lem_235 (fun k => (hb k).2) (fun i => (ha i).2) m).aux_lem_7908 F hG)

theorem aux_eq_lem_9128 (hm : AuxNs563 F F') (t u : aux_sym_340 A) : (aux_sym_352 s t u.aux_sym_159).ex F G = (aux_sym_352 s u t.aux_sym_159).ex F' G := by
  rw [← aux_eq_lem_8255, ← aux_eq_lem_8255, matrix_lem_17 hm, Matrix.transpose_one]
  simp only [aux_eq_lem_236]

theorem aux_le_lem_6809 (hG : 0 < G) {τ : aux_sym_340 A} (hτ : τ.aux_sym_5421 F ≤ 0) (u : aux_sym_340 A) :
    (aux_sym_352 s τ u).ex F G ≤ (aux_sym_352 s (aux_sym_340.aux_decl_189 A) u).ex F G := by
  have h_step_26491 : ((aux_sym_352 0 τ (aux_sym_340.aux_decl_189 A)).shift !₂[0, s]).ex F G ≤ 1 := by
    unfold aux_sym_10314.ex
    split_ifs with h
    · exact zero_le_one
    · rw [aux_sym_10314.aux_eq_lem_397 F (aux_sym_352 0 τ (aux_sym_340.aux_decl_189 A)) h]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hτ hG.le)
  refine ((aux_lem_16649 s τ u).aux_lem_7908 F hG).trans ?_
  rw [aux_sym_10314.aux_eq_lem_6110]
  exact mul_le_of_le_one_right (aux_sym_10314.aux_le_lem_863 F G _) h_step_26491

theorem tendsto_filter_lem_2 {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) :
    Tendsto Prod.snd (aux_decl_214 𝒟 𝒱 : Filter (D × S)) 𝒱 :=
  fun _ hp => eventually_filter_iff_lem_3.2 (Eventually.of_forall fun _ => hp)

theorem filter_le_lem : (aux_sym_265 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

variable {C R : Type} (r : aux_sym_9784 C R)

theorem aux_eq_lem_6814 (c : C) (k : R) : r.aux_sym_159.aux_sym_62 ⟨c, 0⟩ ⟨k, 0⟩ = r.aux_sym_62 ⟨k, 0⟩ ⟨c, 0⟩ := by
  simp only [AuxNs1445.aux_sym_62, AuxNs1445.matrix_eq_lem_252, Matrix.transpose_one, Function.comp_def, Tag.aux_sym_191, neg_zero]

end aux_sym_4249.AuxNs65.AuxNs113
