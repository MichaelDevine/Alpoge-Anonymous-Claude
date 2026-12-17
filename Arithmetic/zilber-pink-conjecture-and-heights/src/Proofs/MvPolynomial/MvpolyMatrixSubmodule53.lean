import Proofs.MvPolynomial.MvpolyMatrixDet244
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank13

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165
open Matrix Set aux_sym_6671.AuxStruct23 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279 MvPolynomial
open AuxNs383.aux_sym_5238 (aux_sym_9434 aux_subset_lem_65)
open aux_sym_9078.F (aux_sym_4243 AuxNs156)
open aux_sym_6671.aux_sym_10665 (aux_sym_364 aux_sym_5701)
variable {D' : AuxStruct54} {κ : Type} [Fintype κ] {θ : aux_sym_3583 D'.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {δ r : ℕ}

variable (θ δ) in
def aux_sym_9867 (y : Fin r → aux_sym_3583 D'.n ℝ) : Set (aux_sym_3583 D'.n ℝ) := {p ∈ {p ∈ D'.X | aux_sym_235 θ δ (Fin.cons p y : Fin (r + 1) → _)} |
  ¬ AuxNs156 D'.X θ D'.aux_sym_3023 {p ∈ D'.X | aux_sym_235 θ δ (Fin.cons p y : Fin (r + 1) → _)} p}
variable (v : aux_sym_6649) (zp : auxDef_11364) (fb : auxDef_11671) (B : D'.Base 3 θ 𝒯)
include v zp fb B
theorem aux_sym_294 (t : ℕ) : ∀ (D : AuxStruct54) (π : Fin r → aux_sym_3583 D.n ℝ → aux_sym_3583 D'.n ℝ) 𝓕, (∀ l, aux_sym_8954 D D' (π l)) → AuxNs34 D (D.aux_sym_5807 3) 𝓕 →
    ∀ Z, aux_sym_9078.F.auxDef_14139 D.X 𝓕 Z → ∃ Y c, aux_sym_9078.F.aux_sym_223 D.X 𝓕 Y ∧ ¬ Z ⊆ Y ∧ ∀ x ∈ Z, x ∉ Y →
      (D.sd x : ℤ) < aux_sym_9078.F.aux_sym_3781 D.X 𝓕 D.aux_sym_1043 Z + t → AuxNs1384 θ c (aux_sym_9867 θ δ fun l => π l x) := by
  induction t with
  | zero => exact fun D π 𝓕 _ a Z z => (a.aux_sym_90 v zp z).imp fun Y y => ⟨0, y.1, y.2.1, fun x u w k =>
      absurd (y.2.2 x u w) (by simpa using k)⟩
  | succ t ih =>
    intro D π 𝓕 p a Z z
    obtain ⟨E, e, h⟩ := aux_decl_266 D D'
    have b := aux_sym_5190 v (aux_sym_4329 v.lv ((v.aux_sym_9982 E).1 3 three_pos))
    have a' := aux_sym_862 v B
    have n0 : ¬ Z ⊆ ∅ := fun l => z.2.1.ne_empty (subset_empty_iff.1 l)
    have c0 := (v.n1 _ _ _ b.n).1 _ _ (aux_lem_17405 h v (aux_lem_18236 h v) a a' b z.1 (V := D'.X) ⟨∅, empty_subset _, by simp⟩)
      (aux_mem_lem_237 v B b (δ := δ) (π := Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)))
        (Fin.cases (aux_decl_305 v h).2 fun l => (p l).comp (aux_decl_305 v h).1))
    have q : ∀ x y, (fun l => (Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)) :
        Fin (r + 1) → aux_sym_3583 E.n ℝ → aux_sym_3583 D'.n ℝ) l (aux_sym_5035 e x y)) = Fin.cons y fun l => π l x := fun x y =>
      funext (Fin.cases (aux_eq_lem_14707 _ _) fun l => congrArg (π l) (aux_eq_lem_4363 _ _))
    by_contra H
    obtain ⟨W, l, w, k⟩ := aux_sym_8070 v.n1 b.n (T := fun W => ∃ Y c, aux_sym_9078.F.aux_sym_223 D.X 𝓕 Y ∧ ¬ Z ⊆ Y ∧ ∀ x ∈ Z, x ∉ Y →
      (D.sd x : ℤ) < aux_sym_9078.F.aux_sym_3781 D.X 𝓕 D.aux_sym_1043 Z + (t + 1 : ℕ) → AuxNs1384 θ c (aux_sym_9867 θ δ (fun l => π l x) ∩ aux_sym_120 e x W))
      ⟨∅, 0, a.n.empty, n0, fun _ _ _ _ => aux_lem_1580 fun _ u => u.2.elim⟩
      (fun _ _ _ ⟨Y, c, aux_sym_2778, y2, h_step_28263⟩ ⟨Y', c', aux_sym_7014, aux_sym_619, aux_sym_2634⟩ l => ⟨_, _, a.n.union _ _ aux_sym_2778 aux_sym_7014,
        fun m => (z.2.2 _ _ aux_sym_2778 aux_sym_7014 m).elim y2 aux_sym_619, fun x u w k => ((h_step_28263 x u (not_or.1 w).1 k).aux_lem_9 (aux_sym_2634 x u (not_or.1 w).2 k)).mono
          fun _ s => (l s.2).imp (And.intro s.1) (And.intro s.1)⟩) c0
      fun ⟨Y, c, aux_sym_2778, y2, h_step_28263⟩ => H ⟨Y, c, aux_sym_2778, y2, fun x u w k => (h_step_28263 x u w k).mono fun y s => ⟨s, aux_sym_3611.2 ⟨u, s.1.1⟩,
        (aux_iff_lem_1557 h x y).2 ⟨aux_subset_lem_65 z.1 u, s.1.1⟩, (congrArg (aux_sym_235 θ δ) (q x y)).mpr s.1.2⟩⟩
    have aux_sym_6643 : ¬ W ⊆ ∅ := fun l => w.2.1.ne_empty (subset_empty_iff.1 l)
    obtain ⟨m, c, W', f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991⟩ := aux_decl_602 v B a h b w fb z fun x y u => (aux_sym_3611.1 (l u).1).1
    have m0 : m ≠ 0 := fun o => k W' f1 f2 ⟨∅, c, a.n.empty, n0, fun x _ _ _ => (aux_sym_3991 o x).mono inter_subset_right⟩
    obtain ⟨Y, c', aux_sym_2778, y2, h_step_28263⟩ := ih E (fun l z => π l fun i => z (e (.inl i))) _ (fun l => (p l).comp (aux_decl_305 v h).1) b W w
    refine k _ (b.n.union _ _ f1 aux_sym_2778) (fun m => (w.2.2 _ _ f1 aux_sym_2778 m).elim f2 y2) ⟨∅, c', a.n.empty, n0, fun x _ _ d =>
      aux_lem_1580 fun y u => ?_⟩
    obtain ⟨F, g1, g2, aux_sym_8244, aux_sym_10718⟩ := aux_sym_9157 x y ⟨u.2.1, (not_or.1 u.2.2).1⟩
    have s := aux_sym_4865 v B a h b w (Z := Z) (V := {p ∈ D'.X | aux_sym_235 θ δ (Fin.cons p fun l => π l x : Fin (r + 1) → _)})
      (fun Y aux_sym_2778 y2 => by_contra fun h_step_28263 => k ∅ b.n.empty aux_sym_6643 ⟨Y, 0, aux_sym_2778, h_step_28263, fun x _ o _ =>
      aux_lem_1580 fun y u => (o (y2 x y u.2.1)).elim⟩) g1 g2 aux_sym_8244 (fun s i => ⟨aux_subset_lem_65 g1.1 i,
        (congrArg (aux_sym_235 θ δ) (q x s)).mp (l (aux_sym_8244 s i)).2.2⟩) (by omega) (by omega) u.1.2
    have := h_step_28263 _ u.2.1 (not_or.1 u.2.2).2 (by omega)
    simp only [aux_eq_lem_4363] at this
    exact this.mono inter_subset_left
theorem aux_sym_425 (δ r : ℕ) : ∃ c, ∀ y : Fin r → aux_sym_3583 D'.n ℝ, (∀ l, y l ∈ D'.X) → AuxNs1384 θ c (aux_sym_9867 θ δ y) := by
  obtain ⟨D, π, p, o⟩ := aux_sym_9569 v D' r
  have a := aux_sym_5190 v (aux_sym_4329 v.lv ((v.aux_sym_9982 D).1 3 three_pos))
  by_contra H
  obtain ⟨Z, -, z, k⟩ := aux_sym_8070 v.n1 a.n (T := fun W => ∃ c, ∀ x ∈ W, AuxNs1384 θ c (aux_sym_9867 θ δ fun l => π l x)) (V := D.X) ⟨0, nofun⟩
    (fun _ _ _ ⟨c, y⟩ ⟨c', z⟩ l => ⟨c + c', fun x u => (l u).elim (fun s => (y x s).le le_self_add) fun s => (z x s).le le_add_self⟩)
    ⟨∅, empty_subset _, by simp⟩ fun ⟨c, y⟩ => H ⟨c, fun s u => let ⟨x, i, j⟩ := o s u; j ▸ y x i⟩
  obtain ⟨Y, c, aux_sym_2778, y2, h_step_28263⟩ := aux_sym_294 v zp fb B (δ := δ) (D.n + 1) D π _ p a Z z
  refine k Y aux_sym_2778 y2 ⟨c, fun x u => h_step_28263 x u.1 u.2 ?_⟩
  obtain ⟨T, t⟩ := (a.snd v).2 Z z
  have := aux_lem_33095 v.n1 a.n t.1.2
  have : D.sd x ≤ D.n := (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans (Module.finrank_fin_fun ℝ).le)
  rw [aux_lem_29336 v.n1 a.n t]
  omega
theorem aux_sym_3750 (δ : ℕ) : ∃ c, ∀ V, AuxNs200 D'.X θ δ V → AuxNs1384 θ c {p ∈ V | ¬ AuxNs156 D'.X θ D'.aux_sym_3023 V p} := by
  obtain ⟨μ, h⟩ := aux_decl_443 (X := D'.X) (θ := θ) δ
  choose c k using aux_sym_425 v zp fb B δ
  refine ⟨(Finset.range (μ + 1)).sup c, fun V u => ?_⟩
  obtain ⟨r, l, y, a, rfl⟩ := h V u
  exact (k r y a).le (Finset.le_sup (Finset.mem_range_succ_iff.2 l))

end aux_sym_6671.AuxNs165
