import Proofs.MvPolynomial.MvpolyMatrixSubmodule58
import Proofs.MvPolynomial.MvpolyMatrixSubgroupEqZero
import Proofs.MvPolynomial.MvpolyFinrankIdealEqZero

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.Q.MvpolySubmoduleNs4
open aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 MvPolynomial aux_sym_4729.K Set aux_sym_10665
open aux_sym_4729 (aux_sym_6058 A AuxStruct114 aux_sym_8270 aux_sym_7604 complexDef_366)
open aux_sym_3620 (Le E)
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243)
open aux_sym_4729.K.P (aux_lem_13039)

theorem aux_sym_4537 {P : Type} {X V W Z : Set P} {𝓕 : Set (P → ℂ)} {aux_sym_1043 : Set P → Prop} (n1 : aux_sym_9078.F.aux_sym_10678) (n : aux_sym_9078.F.AuxStruct322 X 𝓕)
    (o : aux_sym_9078.F.auxDef_1201 X 𝓕 aux_sym_1043 V W) (l : IsLeast {S | aux_sym_1043 S ∧ W ⊆ S} Z) : Maximal (fun Y => aux_sym_9078.F.auxDef_14139 X 𝓕 Y ∧ Y ⊆ V ∩ Z) W := by
  obtain ⟨-, -, -, aux_sym_6544, aux_sym_1186⟩ := n1 _ _ _ n
  refine ⟨⟨o.1, subset_inter o.2.1 l.1.2⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans inter_subset_left)
  have p := (aux_sym_1186 W o.1).2 Y a ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, aux_sym_1043 S ∧ Y ⊆ S ∧ aux_sym_9078.F.dim X 𝓕 S = m}) ⟨Z, l.1.1, b.trans inter_subset_right, rfl⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, aux_sym_1043 S ∧ W ⊆ S ∧ aux_sym_9078.F.dim X 𝓕 S = m}) ⟨_, Z, l.1.1, l.1.2, rfl⟩
  have := aux_sym_6544 _ _ (l.2 ⟨r1, r2⟩)
  unfold aux_sym_9078.F.aux_sym_3781 at *
  omega
theorem of_complex_lem_366 {P κ : Type} [Fintype κ] {X V Z : Set P} {Θ : P → κ → ℂ} {R : ℕ} (v : aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 Θ) V) (z : Z ⊆ X) (a : AuxStruct245 Θ R V)
    (b : AuxStruct245 Θ R Z) : AuxStruct245 Θ R (V ∩ Z) := by
  obtain ⟨T, t, rfl⟩ := v
  intro _ x _ x' u ⟨p, m, o⟩
  obtain ⟨q, aux_sym_1323, s, -, aux_sym_1492⟩ := a _ _ _ _ u ⟨p, m.1, o⟩
  obtain ⟨y, aux_sym_2778, s', s1, y2⟩ := b _ _ _ _ u ⟨p, m.2, o⟩
  refine ⟨y, ⟨⟨z aux_sym_2778, fun f i => ?_⟩, aux_sym_2778⟩, s', s1, y2⟩
  obtain ⟨k, Q, h, -, rfl⟩ := t i
  have e : eval x' Q = 0 := by rw [aux_sym_1492, AuxStruct23.aux_eq_lem_10476 h]; exact mul_eq_zero_of_right _ (aux_sym_1323.2 _ i)
  rw [y2, AuxStruct23.aux_eq_lem_10476 h] at e
  exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ s1)
theorem aux_lem_2726 {g r a b : ℕ} {B : AuxNs6218 g} {l : B.L r} (h : AuxNs6218.aux_sym_1601 l a) (u : a ≤ b) : AuxNs6218.aux_sym_1601 l b :=
  ⟨h.1.imp fun _ k => ⟨k.1, k.2.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ v =>
    ⟨fun i j => (v.1 i j).trans (Int.ofNat_le.2 u), v.2⟩⟩)⟩, h.2.imp fun _ k => ⟨k.1.trans u, k.2⟩⟩
theorem aux_lem_17597 {P κ : Type} [Fintype κ] {V : Set P} {Θ : P → κ → ℂ} {R R' : ℕ} (h : AuxStruct245 Θ R V) (l : R ≤ R') : AuxStruct245 Θ R' V := aux_lem_13039 h l
attribute [local irreducible] aux_sym_4729.A aux_sym_3620.E
variable (a : AuxStruct182) (aux_sym_3597 : auxDef_12621) (aux_sym_407 : auxDef_9569) (aux_sym_1298 : ringHomComplexNormDef) (aux_sym_4696 : auxDef_9620)
include a aux_sym_3597 aux_sym_407 aux_sym_1298 aux_sym_4696
theorem aux_sym_216 {P κ κ' : Type} [Fintype κ] [Fintype κ'] {X V : Set P} {Θ : P → κ → ℂ} {θ : P → κ' → ℂ} (ε : κ' ≃ κ) (aux_sym_2758 : ∀ z k, θ z k = Θ z (ε k))
    (aux_sym_7073 : aux_sym_4243 θ = aux_sym_4243 Θ) {𝒯} (aux_sym_1403 : aux_sym_9078.F.AuxNs400 X Θ 𝒯) {aux_sym_1043 : Set P → Prop} {AuxStruct232 : Set P → ℕ → Prop} (sub : ∀ Z, aux_sym_1043 Z → aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 θ) Z) {F : ℕ → ℕ} {R : ℕ}
    (γ : AuxStruct114 F) (b : aux_sym_6058 R) (n : Fintype.card κ' ≤ F^[2] R) (zp : ∀ Q, F^[1] R ≤ Q → AuxNs893.mvpolyDef_28 X θ aux_sym_1043 AuxStruct232 Q (F Q))
    (hs : ∀ Z ω, ω ≤ F^[8] R → AuxStruct232 Z ω → AuxStruct245 Θ (F^[9] R) Z) (cl : aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 Θ) V) (v : AuxStruct245 Θ R V) :
    {W | aux_sym_9078.F.auxDef_1201 X (aux_sym_4243 Θ) aux_sym_1043 V W}.Finite ∧ {W | aux_sym_9078.F.auxDef_1201 X (aux_sym_4243 Θ) aux_sym_1043 V W}.ncard ≤ aux_sym_8270 F R ∧
      ∀ W, aux_sym_9078.F.auxDef_1201 X (aux_sym_4243 Θ) aux_sym_1043 V W → AuxStruct245 Θ (aux_sym_8270 F R) W := by
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => aux_le_lem_8743 γ h R
  have n' := (Fintype.card_congr ε).ge.trans n
  have gp : aux_sym_7604 (F^[3] R) (complexDef_366 V θ θ) := aux_lem_13039 (aux_sym_10665.self aux_sym_3597 (aux_sym_8675 γ b 2) n n' ε.symm
    (fun p i => by rw [aux_sym_2758, ε.apply_symm_apply]) (aux_lem_17597 v (up (m := 0) (by omega)))) (aux_sym_6198 γ 1 le_rfl)
  obtain ⟨𝒢, c, g1, g2, aux_sym_1654⟩ := aux_sym_9863 aux_sym_3597 (aux_sym_8675 γ b 3) (n.trans (up (by omega))) (n.trans (up (by omega))) aux_sym_407 gp aux_sym_1298 aux_sym_4696 (T := ∅) (fun _ => False.elim)
    (show aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 θ) V by rwa [aux_sym_7073]) (fun w m => ⟨w, ⟨m, fun _ => False.elim⟩, 1, one_ne_zero, (one_smul _ _).symm⟩)
    fun p m => ⟨p, m.1, rfl⟩
  have h_step_15052 : A 20 (F^[3] R) ≤ F^[6] R := aux_sym_6198 γ 3 le_rfl
  obtain ⟨ω, aux_sym_3055, w⟩ := zp _ ((up (n := 3) (by omega)).trans (aux_sym_4729.AuxNs924.aux_le_lem_2368 20 _)) 1
    (aux_sym_4729.K.P.aux_sym_105 ((aux_sym_8675 γ b 3).trans (aux_sym_4729.AuxNs924.aux_le_lem_2368 20 _))) 𝒢 g1 c _ _ g2
  have h_step_41790 : ∀ {j}, Le j (F^[7] R) (A 19 (F^[3] R)) := Le.aux_decl_256 (aux_sym_6198 γ 4 le_rfl)
  replace aux_sym_3055 : ω ≤ F^[8] R := le_trans (by exact_mod_cast aux_sym_3055) (aux_sym_212 γ b 7 (((h_step_41790.add h_step_41790).add (Le.aux_sym_373 (a := 2))).pow (Le.aux_decl_256 (aux_le_lem_9924 γ h_step_15052))))
  rw [← aux_sym_1654, aux_sym_7073] at w
  refine ⟨w.1, w.2.1.trans (aux_sym_3055.trans (up (n := 99) (by omega))), fun W o => ?_⟩
  obtain ⟨-, Z, z, d⟩ := w.2.2 W o
  have no := (a.G.f.fld_1818 _ _ _ _ 𝒯 aux_sym_1403).1
  have aux_sym_7755 := sub Z z.1.1
  rw [aux_sym_7073] at aux_sym_7755
  have k : AuxStruct245 Θ (A 9 (F^[9] R)) W := H.AuxNs3972.aux_sym_158 a.G.f.fld_1254 a.G.f.fld_1818 aux_sym_407 _ _ _ _ 𝒯 _ _ _ aux_sym_1403 (aux_sym_8675 γ b 9) (n'.trans (up (by omega)))
    ((a.G.f.fld_1254 _ _ _ no).1 _ _ cl aux_sym_7755) (aux_sym_4537 a.G.f.fld_1254 no o z)
    (of_complex_lem_366 cl (fun _ m => aux_sym_7755.elim fun _ u => (u.2.le m).1) (aux_lem_17597 v (up (m := 0) (by omega))) (hs Z ω aux_sym_3055 d))
  exact aux_lem_17597 k ((aux_sym_6198 γ 1 le_rfl).trans (up (n := 99) (by omega)))
theorem aux_decl_42 : auxDef_12980 := by
  intro lm F S x ⟨fa, ht, zp⟩ g r M R B lv aux_sym_8806 s Θ
  have γ := x.aux_sym_8744.toAuxStruct114
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => aux_le_lem_8743 γ h R
  obtain ⟨h, 𝒟, ε, f, e, k⟩ := aux_sym_1950 a lm fa lv r B
  obtain ⟨t, n, -⟩ := k R _ b aux_sym_8806.2 ((aux_sym_3620.aux_le_lem_6896 95 M).trans aux_sym_8806.1) (aux_le_lem_461 (m := 0) γ b le_rfl) (aux_lem_4814 s (up (m := 0) (by omega)))
  have hs : ∀ m (l : B.L r) y, aux_sym_7570 l y → AuxNs6218.aux_sym_1601 l (F^[m + 1] R) → AuxStruct245 Θ (F^[m + 1 + 1] R) (aux_sym_1032 M (aux_sym_179 l y)) := fun m l y c d =>
    aux_lem_17597 (Θ := Θ) (ht g M ⟨lv.1, (Nat.factorial_dvd_factorial (aux_sym_3620.aux_le_lem_9176 (by omega) _)).trans lv.2⟩ _ f _ (aux_lem_9220 t (up (by omega))) l y c d)
      (aux_le_lem_9924 γ le_rfl)
  have aux_sym_2758 : ∀ z k, f.aux_sym_251.θ z k = Θ z (ε k.1, k.2) := fun x i => congrArg (· * (S.C B.D).θ M x.2 i.2) (e x.1 i.1)
  obtain ⟨𝒯, aux_sym_1403⟩ := h.mod
  refine ⟨fun l y c d => aux_lem_17597 (hs 0 l y c (aux_lem_2726 d (up (m := 0) (by omega)))) (up (n := 99) (by omega)), fun V cl v => ?_⟩
  refine aux_sym_216 a aux_sym_3597 aux_sym_407 aux_sym_1298 aux_sym_4696 (θ := f.aux_sym_251.θ) (AuxStruct232 := AuxStruct232 M) (ε.prodCongr (.refl _)) aux_sym_2758 (aux_sym_2832.aux_sym_604.aux_eq_lem_2414 (ε.prodCongr (.refl _)) aux_sym_2758 _) aux_sym_1403
    (fun Z z => (f.spec.sub Z z).1.1) γ b (n.trans (aux_le_lem_9924 γ le_rfl)) (fun Q l => zp g M lv _ f Q (aux_lem_9220 t l)) ?_ cl v
  rintro _ ω u ⟨l, y, c, d, rfl⟩
  exact hs 7 l y c (aux_lem_2726 d u)
end AuxNs5875.Q.MvpolySubmoduleNs4
