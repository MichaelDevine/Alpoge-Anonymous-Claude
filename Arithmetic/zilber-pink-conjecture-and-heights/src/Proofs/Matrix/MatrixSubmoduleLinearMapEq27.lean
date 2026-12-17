import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq23
import Proofs.Matrix.MatrixEq12
import Proofs.Matrix.MatrixSubmoduleLinearMap96
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq22
import Proofs.Matrix.MatrixRingHomSubgroup5

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AuxNs1671.AuxNs6376
open aux_sym_6671 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.AuxStruct26 aux_sym_6671.L aux_sym_6671.AuxStruct54 Matrix Module
open aux_sym_9078 (aux_sym_5591 aux_sym_3628)
open aux_sym_9078.F (AuxNs39)
variable {D D' E : AuxStruct54} {σ : ℂ ≃+* ℂ} {T : AuxNs3698 D} {T' : AuxNs3698 D'} {P : AuxNs3698 E}

theorem aux_sym_1427 (y : AuxStruct119) {α : aux_sym_9930 D'.n D.n ℚ} {p p' q u v} (pa : Pair T T') (h : D.Hom D' α)
    (on : ∀ x ∈ D'.X, ∃ z ∈ D.X, aux_sym_4062 α *ᵥ z = x) (aux_sym_6786 : Function.Surjective α.mulVecLin) (m : T.AuxNs1714 σ p p' u)
    (m' : T'.AuxNs1714 σ (aux_sym_4062 α *ᵥ p) q v) : ∃ β, D.Hom D' β ∧ aux_sym_41 v * aux_sym_7848 α = aux_sym_7848 β * aux_sym_41 u ∧ q = aux_sym_4062 β *ᵥ p' := by
  obtain ⟨U, c, c', t⟩ := (y.aux_sym_9828 D).1
  have hd : ∀ a ∈ D.aux_sym_5619 U, ∀ x ∈ D'.X, aux_sym_8701 D' x (α *ᵥ a) := fun a p x q => by
    obtain ⟨z, s, rfl⟩ := on x q
    exact aux_lem_23446 h.1 ((c' a).1 p z s)
  obtain ⟨β, aux_sym_2211, rk, li, -, z, r⟩ := aux_sym_216 y.m0 y.aux_sym_1390 aux_sym_8566.aux_sym_10676 y.graph pa h m m' c c' t fun a p => ⟨_, aux_lem_14039 m' (hd a p)⟩
  obtain ⟨-, a', -, aux_sym_1945, -⟩ := T.wf _ _ _ _ m
  obtain ⟨-, b', -, aux_sym_3836, -⟩ := T'.wf _ _ _ _ m'
  have h_step_52094 : Function.Surjective β.mulVecLin := LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (rk.trans (by
    rw [Matrix.rank, LinearMap.range_eq_top.2 aux_sym_6786, finrank_top])))
  have e : q = aux_sym_4062 β *ᵥ p' := sub_eq_zero.1 (aux_eq_zero_lem_300 D'.mem (aux_lem_10768 fun s x => by
    rw [show _ *ᵥ x = 0 from aux_sym_10238 (W := ⊥) (fun x _ => ?_) x aux_lem_29828, zero_mulVec]
    obtain ⟨x, rfl⟩ := h_step_52094 x
    obtain ⟨a, p, b, n, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    have g : α *ᵥ b = β *ᵥ b := aux_lem_30062 (by
      rw [← (aux_iff_lem_1864 aux_sym_3836).1 (aux_lem_14039 m' (hd b n)), ← aux_sym_587, mulVec_mulVec, (aux_iff_lem_888 aux_sym_1945 aux_sym_3836).1 li, ← mulVec_mulVec,
        (aux_iff_lem_1864 aux_sym_1945).1 (aux_lem_14039 m ((c' b).1 n)), aux_sym_587])
    rw [mulVecLin_apply, mulVec_add, aux_eq_lem_16176, mulVec_add, show _ *ᵥ aux_sym_8218 _ = 0 from z a p, aux_sym_6328,
      sub_mulVec, show _ *ᵥ aux_sym_8218 _ = 0 from aux_lem_23446 aux_sym_2211 ((c' b).1 n p' a'), ← g, show _ *ᵥ aux_sym_8218 _ = 0 from hd b n q b', sub_zero,
      add_zero]
    exact zero_mem _))
  exact ⟨β, (r e).1, (aux_iff_lem_888 aux_sym_1945 aux_sym_3836).1 li, e⟩

section
variable {R S : Type} [CommRing R] [CommRing S] {m n : ℕ} (f : Fin m → Fin n)
theorem aux_eq_lem_3826 {A B : aux_sym_9930 m n R} (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B := Matrix.toLin'.injective (LinearMap.ext h)
def aux_sym_10991 : aux_sym_9930 m n ℚ := Matrix.of fun i j => if f i = j then 1 else 0
theorem eq_of_ring_hom_lem_75 (φ : ℚ →+* S) (z : aux_sym_3583 n S) : (aux_sym_10991 f).map φ *ᵥ z = z ∘ f := funext fun i => by
  simp [aux_sym_10991, mulVec, dotProduct, apply_ite φ, -eq_ratCast]
end

theorem aux_sym_3763 (y : AuxStruct119) (f : Fin D.n → Fin E.n) {p p' q u v} (pa : Pair P T)
    (hb : ∀ x z, (ad E.L ℚ x *ᵥ z) ∘ f = ad D.L ℚ (x ∘ f) *ᵥ (z ∘ f)) (hX : ∀ z ∈ E.X, z ∘ f ∈ D.X)
    (on : ∀ x ∈ D.X, ∃ z ∈ E.X, z ∘ f = x) (aux_sym_6786 : ∀ x : aux_sym_3583 D.n ℚ, ∃ z, z ∘ f = x) (m : P.AuxNs1714 σ p p' u)
    (m' : T.AuxNs1714 σ (p ∘ f) q v) : ∃ β, E.Hom D β ∧ (∀ z, aux_sym_41 v *ᵥ (z ∘ f) = aux_sym_7848 β *ᵥ aux_sym_41 u *ᵥ z) ∧ q = aux_sym_4062 β *ᵥ p' := by
  have e1 : ∀ z, aux_sym_10991 f *ᵥ z = z ∘ f := eq_of_ring_hom_lem_75 f (RingHom.id ℚ)
  have e2 : ∀ z, aux_sym_4062 (aux_sym_10991 f) *ᵥ z = z ∘ f := eq_of_ring_hom_lem_75 f (Rat.castHom ℝ)
  have aux_sym_7858 : ∀ z, aux_sym_7848 (aux_sym_10991 f) *ᵥ z = z ∘ f := eq_of_ring_hom_lem_75 f (algebraMap ℚ aux_sym_7833)
  obtain ⟨β, a, b, c⟩ := aux_sym_1427 y (α := aux_sym_10991 f) pa ⟨fun x => aux_eq_lem_3826 fun z => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, e1, e1, e1, hb], fun z h => (e2 z).symm ▸ hX z h⟩
    (fun x h => (on x h).imp fun z k => ⟨k.1, (e2 z).trans k.2⟩) (fun x => (aux_sym_6786 x).imp fun z k => (e1 z).trans k) m
    ((e2 p).symm ▸ m')
  exact ⟨β, a, fun z => by rw [← aux_sym_7858, mulVec_mulVec, b, mulVec_mulVec], c⟩

variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem aux_sym_2780 {α : Type} (x : aux_sym_3583 D.n α) (x' : aux_sym_3583 D'.n α) : (aux_sym_297 e x x' ∘ fun a => e (.inl a)) = x := funext aux_eq_lem_9479
theorem aux_eq_lem_7227 {α : Type} (x : aux_sym_3583 D.n α) (x' : aux_sym_3583 D'.n α) : (aux_sym_297 e x x' ∘ fun a => e (.inr a)) = x' := funext aux_eq_lem_11551
theorem aux_decl_604 (A : aux_sym_9930 D.n E.n ℚ) (B : aux_sym_9930 D'.n E.n ℚ) : ∃ C : aux_sym_5046 E.n ℚ, ∀ (S : Type) [CommRing S] (φ : ℚ → S) z,
    C.map φ *ᵥ z = aux_sym_297 e (A.map φ *ᵥ z) (B.map φ *ᵥ z) :=
  ⟨Matrix.of (aux_sym_297 e (R := aux_sym_3583 E.n ℚ) A B), fun S _ φ z => funext fun i => by
    show (fun j => φ (aux_sym_297 e (R := aux_sym_3583 E.n ℚ) A B i j)) ⬝ᵥ z = _
    obtain ⟨a | a, rfl⟩ := e.surjective i
    · exact (congrArg (fun t : aux_sym_3583 E.n ℚ => (fun j => φ (t j)) ⬝ᵥ z) (aux_eq_lem_9479 a)).trans (aux_eq_lem_9479 (e := e) (x := A.map φ *ᵥ z) a).symm
    · exact (congrArg (fun t : aux_sym_3583 E.n ℚ => (fun j => φ (t j)) ⬝ᵥ z) (aux_eq_lem_11551 a)).trans (aux_eq_lem_11551 (e := e) (x' := B.map φ *ᵥ z) a).symm⟩

theorem aux_decl_100 (y : AuxStruct119) (h : auxDef_688 e) (pa : Pair P T) (pa' : Pair P T') {a a' v b b' v' z u} (m : T.AuxNs1714 σ a a' v)
    (m' : T'.AuxNs1714 σ b b' v') (n : P.AuxNs1714 σ (aux_sym_297 e a b) z u) : ∃ w, P.AuxNs1714 σ (aux_sym_297 e a b) (aux_sym_297 e a' b') w := by
  have a0 := (T.wf _ _ _ _ m).1
  have aux_sym_3389 := (T'.wf _ _ _ _ m').1
  obtain ⟨β₁, h1, l1, e1⟩ := aux_sym_3763 y (fun a => e (.inl a)) pa (fun x z => by
      obtain ⟨c, d, rfl⟩ := aux_eq_lem_12433 e x
      obtain ⟨c', d', rfl⟩ := aux_eq_lem_12433 e z
      rw [h.1, aux_eq_lem_9546, aux_sym_2780, aux_sym_2780, aux_sym_2780]) (fun z k => by
      obtain ⟨c, d, rfl⟩ := aux_eq_lem_12433 e z
      rw [aux_sym_2780]; exact ((h.2.1 c d).1 k).1) (fun x k => ⟨_, (h.2.1 x b).2 ⟨k, aux_sym_3389⟩, aux_sym_2780 _ _⟩) (fun x => ⟨_, aux_sym_2780 x 0⟩) n
    ((aux_sym_2780 a b).symm ▸ m)
  obtain ⟨β₂, h2, aux_sym_1247, e2⟩ := aux_sym_3763 y (fun a => e (.inr a)) pa' (fun x z => by
      obtain ⟨c, d, rfl⟩ := aux_eq_lem_12433 e x
      obtain ⟨c', d', rfl⟩ := aux_eq_lem_12433 e z
      rw [h.1, aux_eq_lem_9546, aux_eq_lem_7227, aux_eq_lem_7227, aux_eq_lem_7227]) (fun z k => by
      obtain ⟨c, d, rfl⟩ := aux_eq_lem_12433 e z
      rw [aux_eq_lem_7227]; exact ((h.2.1 c d).1 k).2) (fun x k => ⟨_, (h.2.1 a x).2 ⟨a0, k⟩, aux_eq_lem_7227 _ _⟩) (fun x => ⟨_, aux_eq_lem_7227 0 x⟩) n
    ((aux_eq_lem_7227 a b).symm ▸ m')
  obtain ⟨β, st⟩ := aux_decl_604 (e := e) β₁ β₂
  have s1 : ∀ z, β *ᵥ z = aux_sym_297 e (β₁ *ᵥ z) (β₂ *ᵥ z) := st ℚ id
  have s2 : ∀ z, aux_sym_4062 β *ᵥ z = aux_sym_297 e (aux_sym_4062 β₁ *ᵥ z) (aux_sym_4062 β₂ *ᵥ z) := st ℝ _
  have aux_sym_7098 : ∀ z, aux_sym_7848 β *ᵥ z = aux_sym_297 e (aux_sym_7848 β₁ *ᵥ z) (aux_sym_7848 β₂ *ᵥ z) := st aux_sym_7833 _
  obtain ⟨u', w, n', -⟩ := (y.m0 E P σ _ _ u n).1
  obtain ⟨s, aux_sym_3055, -⟩ := (y.m0 D T σ _ _ v m).1
  obtain ⟨s', aux_sym_2416, -⟩ := (y.m0 D' T' σ _ _ v' m').1
  have aux_sym_3044 : ∀ {v : ℕ → aux_sym_5046 D.n ℤ} {v' : ℕ → aux_sym_5046 D'.n ℤ}, AuxNs6696 v → AuxNs6696 v' → AuxNs6696 fun N => aux_sym_3452 e (v N) (v' N) :=
    fun c c' N N' p d => aux_iff_lem_415.2 ⟨c N N' p d, c' N N' p d⟩
  have k : aux_sym_3452 e (aux_sym_41 v) (aux_sym_41 v') = aux_sym_7848 β * aux_sym_41 u := aux_eq_lem_3826 fun z => by
    obtain ⟨c, d, rfl⟩ := aux_eq_lem_12433 e z
    rw [aux_eq_lem_9546, ← mulVec_mulVec, aux_sym_7098, ← l1, ← aux_sym_1247, aux_sym_2780, aux_eq_lem_7227]
  have aux_sym_5336 : aux_sym_41 (fun N => aux_sym_3452 e (v N) (v' N) * u' N) = aux_sym_7848 β := by rw [aux_eq_lem_308, aux_eq_lem_7893, k, mul_assoc, w.i, mul_one]
  have aux_sym_5555 : aux_sym_7848 β * aux_sym_41 (fun N => u N * aux_sym_3452 e (s N) (s' N)) = 1 := by
    rw [aux_eq_lem_308, ← mul_assoc, ← k, aux_eq_lem_7893, aux_eq_lem_13952, aux_sym_3055.i, aux_sym_2416.i, aux_eq_lem_6714]
  have un : IsUnit β := mulVec_injective_iff_isUnit.1 fun c d f => aux_lem_30062 (by
    rw [← one_mulVec (aux_sym_4055 c), ← one_mulVec (aux_sym_4055 d), ← mul_eq_one_comm.1 aux_sym_5555, ← mulVec_mulVec, ← mulVec_mulVec, aux_sym_587, aux_sym_587, f])
  have c1 := (aux_sym_3044 aux_sym_3055.c aux_sym_2416.c).mul w.symm.c
  obtain ⟨B, rfl⟩ := aux_eq_lem_8362 c1 aux_sym_5336
  obtain ⟨β', i⟩ := un.exists_left_inv
  obtain ⟨C, rfl⟩ := aux_eq_lem_8362 (w.c.mul (aux_sym_3044 aux_sym_3055.symm.c aux_sym_2416.symm.c)) (β := β') (by
    rw [← one_mul (aux_sym_41 _), ← aux_eq_lem_885, ← i, aux_eq_lem_11842, mul_assoc, aux_sym_5555, mul_one])
  have i' : C * B = 1 := aux_lem_3805 (by rw [aux_eq_lem_7136, i]; exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  let γ : aux_sym_5527 E.n := ⟨B, C, mul_eq_one_comm.1 i', i'⟩
  have aux_sym_2211 : E.Hom E (aux_sym_3395 B) := ⟨fun x => aux_eq_lem_3826 fun z => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, s1, s1, s1, h.1, aux_eq_lem_9546, aux_eq_lem_4663 h1.1, aux_eq_lem_4663 h2.1],
    fun x k => (s2 x).symm ▸ (h.2.1 _ _).2 ⟨h1.2 x k, h2.2 x k⟩⟩
  have aux_sym_10896 : aux_sym_47 γ = (aux_sym_4062 (aux_sym_3395 B)).mulVec := (aux_sym_122.aux_eq_lem_9447 γ).symm
  have g : γ ∈ E.aux_sym_5807 3 := Subgroup.subset_closure ⟨⟨fun x => aux_lem_3805 (by
      rw [aux_eq_lem_7136, aux_eq_lem_7136, aux_eq_lem_12811, aux_eq_lem_12811, aux_eq_lem_11509]; exact aux_sym_2211.1 _), by
      rw [aux_sym_10896]; exact (aux_lem_290 E E _ ⟨(rank_of_isUnit _ un).trans (Fintype.card_fin _), rfl, aux_sym_2211⟩).1⟩,
    aux_lem_30736 (aux_lem_4726 ((aux_iff_lem_1224 c1 (AuxNs6696.const B)).2 (aux_sym_5336.trans (aux_lem_10617 B).symm) 3 three_pos)) (by
      rw [← one_mul (1 : aux_sym_5046 E.n ℤ)]
      exact aux_sym_6724 (aux_lem_9237 (T.wf _ _ _ _ m).2.2.1 (T'.wf _ _ _ _ m').2.2.1) (P.wf _ _ _ _ n').2.2.1)⟩
  have := ((y.m0 E P σ _ _ u n).2.2.1 γ g).1
  rw [aux_sym_10896, s2, ← e1, ← e2] at this
  exact ⟨_, this⟩

open aux_sym_9078.aux_sym_918 in
theorem aux_lem_19665 (G : aux_sym_2832.AuxStruct184) {g M c 𝒯} (hg : aux_sym_2832.aux_sym_8606 g M c 𝒯) (aux_sym_9946 : 3 ∣ M) (hσ : σ (aux_sym_9078.aux_sym_9820 M) = aux_sym_9078.aux_sym_9820 M) {τ τ' : aux_sym_3628 g}
    (h : AuxNs39 (aux_sym_9078.aux_sym_5808 g) (aux_sym_9078.aux_sym_9136 M) σ τ τ') : ∃ v, aux_sym_9078.AuxNs1714 σ τ τ' v ∧ aux_sym_9078.AuxNs1940 3 (v 3) 1 := by
  obtain ⟨t, v, m, k, e, hk⟩ := hg.aux_sym_7594 σ τ h.1
  have M0 := hg.aux_sym_5190.1
  have h2 : 0 < 2 * M ^ 2 := by positivity
  have d : ((2 * M ^ 2 : ℕ) : ℤ) ∣ k - 1 := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hk.symm.trans hσ)
    have : (M : ℂ) ≠ 0 := by exact_mod_cast M0.ne'
    rw [mul_comm (n : ℂ), ← mul_add, mul_right_inj' Complex.two_pi_I_ne_zero] at hn
    refine ⟨n, Int.cast_injective (α := ℂ) ?_⟩
    push_cast
    field_simp at hn
    linear_combination hn
  have c : aux_sym_9078.AuxNs1940 (2 * M ^ 2) (v (2 * M ^ 2)) 1 := by
    rw [e, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · have := d.mul_right ((1 : Matrix (Fin g) (Fin g) ℤ) i j)
      rwa [sub_mul, one_mul] at this
    all_goals simp [one_apply]
  obtain ⟨κ, aux_sym_5270, V⟩ := m.val
  have p : aux_sym_5591 (aux_sym_9078.aux_sym_9136 M t) fun i => σ (aux_sym_9078.aux_sym_9136 M τ i) := ⟨κ, aux_sym_5270, funext fun i => by
    have := V M _ h2 dvd_rfl fun a => (i a : ℕ)
    rw [aux_lem_17960 G.f.fld_1296 t M0 (w := fun a => (i a : ℕ)) fun a => by
      have := Finset.dvd_sum (s := Finset.univ) fun b _ => (c a b).mul_right (i b : ℕ)
      rwa [show ∑ b, _ = ((v (2 * M ^ 2) - 1) *ᵥ fun b => ((i b : ℕ) : ℤ)) a from rfl, sub_mulVec, one_mulVec] at this] at this
    simp only [Int.cast_natCast] at this
    exact this⟩
  obtain ⟨γ, u, rfl⟩ := hg.base.sep t m.tgt τ' h.2.1 (aux_lem_29024 p h.2.2)
  obtain ⟨ε, c1, c2⟩ := aux_eq_lem_12459 G.f.fld_1768 γ (hg.base.aux_sym_6874 γ u)
  have d3 : 3 ∣ 2 * M ^ 2 := (aux_sym_9946.pow two_ne_zero).mul_left 2
  refine ⟨_, c2 t m.tgt ▸ of_ring_hom_complex_lem_66 G.aux_sym_1992 m ε (.inl (aux_sym_7137 (hg.aux_sym_5190.2.1.mul_left 2) c1)), ?_⟩
  rw [← one_mul (1 : aux_sym_9078.AuxNs196 g ℤ)]
  exact aux_sym_10034 (aux_sym_7137 (aux_sym_9946.mul_left 2) c1) (aux_sym_10467 (m.aux_sym_6375 3 _ h2 d3) (aux_sym_7137 d3 c))

theorem aux_lem_15235 (a : AuxStruct182) (y : AuxStruct119) (S : aux_sym_10109) : ringHomComplexDef_7 S := by
  refine fun g => aux_sym_2832.AuxNs1460.mono (a.b.fld_134 g) fun M M0 ⟨c, 𝒯, hg⟩ r 𝔲 𝒟 aux_sym_9946 B => ?_
  obtain ⟨aux_sym_10261, al⟩ := (S.C B.D).base M M0 aux_sym_9946
  obtain ⟨h_step_10285, z0, aux_sym_1305⟩ := aux_sym_168 (aux_sym_2832.iff_of_complex_lem_70.1 (aux_sym_2832.aux_mem_lem_50 M0)) al
  obtain ⟨ζ, z, f⟩ := aux_sym_168 z0 ((S.C B.E).base 3 three_pos dvd_rfl).2
  refine ⟨ζ, z, fun σ s x hx => ?_⟩
  obtain ⟨s1, s2⟩ := aux_sym_1305 σ (f σ s).1
  obtain ⟨T, -, -, c1⟩ := a.b.aux_sym_1388 g r M M0 hg.aux_sym_7594 σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 aux_sym_9946 s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := of_complex_lem_422 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := aux_lem_17904 (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.aux_sym_82 h.2.1.1) (aux_sym_10261.model.ne _ h.2.1.2)
    (aux_lem_29024 (aux_lem_7253 c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, aux_sym_8244, e'⟩ := (aux_sym_10261.sep p c2.2.1 _ h.2.1.2).1 h2
  have aux_sym_1545 : ∀ T ∈ aux_sym_2832.aux_sym_10858 g r, aux_sym_9078.aux_sym_9136 M (aux_sym_2832.aux_sym_358 T) = fun k => aux_sym_2832.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have aux_sym_8248 : aux_sym_2832.aux_sym_358 w = aux_sym_2832.aux_sym_358 T := by
    rw [(((a.l.fld_1691 g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [aux_sym_2832.aux_sym_358, aux_sym_2832.aux_sym_161]
  obtain ⟨v, m1, aux_sym_10146⟩ := aux_lem_19665 a.G hg aux_sym_9946 s1 (τ := aux_sym_2832.aux_sym_358 x.1) (τ' := aux_sym_2832.aux_sym_358 x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine aux_lem_29024 (y := aux_sym_9078.aux_sym_9136 M (aux_sym_2832.aux_sym_358 T)) ?_ ?_
    · rw [aux_sym_1545 _ hx.1, aux_sym_1545 _ c1.2.1]; exact aux_lem_13760 _ c1.2.2
    · rw [← aux_sym_8248, aux_sym_1545 _ g2.1, aux_sym_1545 _ h.2.1.1, e]; exact aux_lem_13760 _ ((((a.b.aux_sym_9596 g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨aux_sym_9788, t1, t2⟩ := y.aux_sym_6922 g _ _ _ B.aux_sym_10830
  obtain ⟨u1, aux_sym_1112, -⟩ := t2 σ _ _ v m1 aux_sym_10146
  obtain ⟨z', aux_sym_8753, aux_sym_3185, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl (f σ s).2).1 (B.aux_decl_311 x) (aux_lem_4089 hx)
  have aux_sym_8362 := ((y.m0 _ (auxDef_13783 (S.C B.D)) σ _ _ u m).2.2.1 δ (aux_sym_10111 aux_sym_9946 aux_sym_8244)).1
  rw [← e'] at aux_sym_8362
  exact aux_decl_100 y B.aux_sym_10405 (P := auxDef_13783 (S.C B.E)) (y.aux_sym_6886 g _ _ _ B.aux_sym_10830 aux_sym_9788 t1 _ _) (y.pc _ _ _ (S.C B.D)) aux_sym_1112 aux_sym_8362 aux_sym_3185
end AuxNs1671.AuxNs6376
