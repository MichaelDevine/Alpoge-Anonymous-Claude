import Proofs.NumberField.NumberFieldDerivationMvpolyExists
import Proofs.NumberField.NumberFieldMvpolyMatrixEq38
import Proofs.MvPolynomial.MvpolyPolyIdealEqZero5
import Proofs.MvPolynomial.MvpolyPolyMatrixLe12
import Proofs.MvPolynomial.MvpolyPolyIdealNeZero11

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_4729.Z.AuxNs2199
open aux_sym_6671 aux_sym_6671.Z aux_sym_6671.H Matrix MvPolynomial
open aux_sym_9078.F (aux_sym_4014 mvpolyIdealComplexDef_8)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958 Indep)
open aux_sym_3900 (AuxStruct23 aux_sym_899 aux_sym_2727)
attribute [local irreducible] A

theorem aux_sym_5449 (h0 : aux_sym_2832.aux_sym_7288.auxDef_6) (p1 : aux_sym_9078.F.aux_sym_918) (s1 : aux_sym_9078.aux_sym_3096.aux_sym_918) (aux_sym_7098 : aux_sym_9078.aux_sym_3096.aux_sym_7320) (sec : auxDef_4329) (aux_sym_5026 : mvpolyIdealComplexDef_39) (ib : mvpolyPolyIdealDef_3) (aux_sym_8265 : auxDef_2007) :
    auxDef_4029 := by
  intro aux_sym_9137 hn eq sp aux_sym_1009 aux_sym_4711 aux_sym_1303 aux_sym_2767 s κ _ η I R b n pre ι _ J k _ y n' hI ⟨c₀, hc₀⟩ ⟨h, Ξ, m, i, e, C, le, aux_sym_6713, H, H0⟩ hy ind hk
  classical
  obtain ⟨δ, S⟩ := aux_sym_3900.aux_lem_20909 η I pre.1
  have aux_sym_10836 := (aux_sym_842 pre.1).trans n
  obtain ⟨E, hE⟩ : ∃ E, E = 3 ^ i * e := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * E * s + s + 1 := ⟨_, rfl⟩
  have nm := aux_sym_373 b le aux_sym_10836 hE ht
  have B : ∀ j, aux_sym_6058 (A j R) := fun j => aux_lem_12693 b (aux_le_lem_2368 j R)
  have aux_sym_1895 : ∀ i j k, i + j ≤ k → A i (A j R) ≤ A k R := fun i j k h => (aux_eq_lem_9196 i j R).trans_le (aux_le_lem_6523 h R)
  obtain ⟨aux_sym_9065, fr⟩ := aux_sym_2767 ℂ κ s (A 1 R) δ η I (B 1) (n.trans (aux_le_lem_2368 1 R)) S (pre.mono (aux_le_lem_2368 1 R)).2 (t * i + 1) (by omega)
  obtain ⟨L, hL⟩ : ∃ L, L = aux_sym_899 δ (Set.range η ∪ Set.range η⁻¹) (t * i + 1) := ⟨_, rfl⟩
  rw [← hL, ← aux_eq_lem_3028] at aux_sym_9065 fr
  have : Fintype L := (hL ▸ S.aux_sym_9607 _).fintype
  replace aux_sym_9065 : ∀ j, 2 ≤ j → Fintype.card L ≤ A j R := fun j l => (Nat.card_eq_fintype_card.ge.trans aux_sym_9065).trans (aux_le_lem_6523 l R)
  let π : κ → L := fun c => ⟨η c, hL.ge (aux_sym_3900.mono (Nat.zero_le _) (.inl ⟨c, rfl⟩))⟩
  let ξ : L → ℂ := fun a => RingHom.id ℂ a
  choose fa fb f1 f2 aux_sym_2616 aux_sym_9157 using fun q : L => fr q q.2
  have aux_sym_1102 : AuxStruct28 (A 8 R) ξ (π ∘ I) := ⟨pre.1, fun q => (eq s κ η I _ (B 3) (n.trans (aux_le_lem_2368 _ _)) (pre.mono (aux_le_lem_2368 _ _)) q
    (aux_lem_11134 (K.aux_lem_21178 (B 2) (n.trans (aux_le_lem_2368 _ _)) (aux_lem_29793 (f1 q)) (aux_lem_29793 (f2 q)) ((aux_sym_970 _ _).trans_ne (aux_sym_2616 q))
      (by rw [aux_sym_970, aux_sym_970]; exact aux_sym_9157 q)) (aux_sym_1895 1 2 3 le_rfl))).mono (aux_sym_1895 _ 3 8 (by omega))⟩
  obtain ⟨g, f, g1, nz, aux_sym_9083⟩ := aux_sym_3900.aux_decl_946 (RingHom.id ℂ) π (I := I) (η := η) sec S hL.ge (fun c => .inl ⟨c, rfl⟩) aux_sym_1102.aux_decl_33 rfl aux_sym_6713 H H0
  rw [← hE] at aux_sym_9083
  have u0 : (π (J c₀)).1 = 1 := hc₀
  obtain ⟨a₀, a0, b₀, aux_sym_3389, aux_sym_8744, hz⟩ := aux_sym_3900.norm_eval_ne_zero_of_mvpoly_lem (RingHom.id ℂ) p1 aux_sym_5026 ib S hL.ge (fun c => π (J c)) u0 (by positivity) g1 nz aux_sym_9083
  have pr := (p1 L aux_sym_4014 ξ).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have h_step_23250 := aux_le_lem_6523 (show 1 ≤ 8 by omega) R
  have aux_sym_5655 := aux_le_lem_6523 (show 8 ≤ 10 by omega) R
  obtain ⟨a₁, b₁, d1, d2, aux_sym_8407, e1⟩ := aux_sym_1009 s L ξ _ _ (B 8) (aux_sym_9065 8 (by omega)) aux_sym_1102 a₀ b₀ (|C| ^ t) aux_sym_3389 fun y hy u => (aux_sym_8744 y hy u).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega)) (by positivity))
  let G : Set L × L × L × L → MvPolynomial L ℂ := fun u => X u.2.1 ^ t * X u.2.2.1 ^ E * X u.2.2.2 ^ (m * t + E)
  obtain ⟨a₂, b₂, p2, aux_sym_838, aux_sym_6544, hQ⟩ := aux_sym_4711 s L ξ _ _ (B 10) (aux_sym_9065 10 (by omega)) (aux_sym_1102.mono aux_sym_5655) {u // ∃ Q, aux_sym_4592 ξ (a₁ * G u) b₁ u.1 Q} a₁ b₁
    (fun u => G u.1) (fun u => u.1.1) ((aux_sym_1184 (B 9) (aux_sym_9065 9 (by omega))).trans (aux_sym_1895 1 9 10 le_rfl)) (d1.trans (aux_sym_1895 _ 8 10 (by omega)))
    (d2.trans (aux_sym_1895 _ 8 10 (by omega))) (fun c => (pr.mem_or_mem c).elim (fun c => (pr.mem_or_mem (by
      have := add_mem e1 (Ideal.mul_mem_right b₀ _ c)
      rwa [sub_add_cancel] at this)).elim a0 aux_sym_8407) aux_sym_8407) fun u => ⟨aux_lem_8133 (B 10) s1 _ _ _ (by omega), u.2⟩
  have aux_sym_5359 := aux_sym_1895 40 10 60 (by omega)
  replace p2 := of_mvpoly_lem_194 p2 aux_sym_5359
  replace aux_sym_838 := of_mvpoly_lem_194 aux_sym_838 aux_sym_5359
  have aux_sym_1168 : ∀ {P : MvPolynomial L ℂ}, AuxNs30 (A 60 R) P → eval ξ P = 0 → P ∈ mvpolyIdealComplexDef_8 aux_sym_4014 ξ := fun p u =>
    Ideal.subset_span ⟨fun m => aux_mem_lem_1340 (p.2 m), u⟩
  choose Q aux_sym_1323 aux_sym_1492 aux_sym_4257 using aux_sym_1102.2
  have aux_sym_6283 : ∀ j ≤ 63, Indep ((fun j => (y j : ℂ)) ∘ I) (A 7 (A j R)) := fun j l => complex_iff_of_intermediate_field_lem.1 (aux_lem_27666 ind (aux_sym_1895 7 j 70 (by omega)))
  obtain ⟨y', -, e', u1⟩ := (pre.mono (aux_le_lem_2368 2 R)).ext eq (B 2) (n.trans (aux_le_lem_2368 _ _)) (P := fun q : L => map (algebraMap ℤ ℂ) (fb q))
    (fun q => ⟨aux_lem_29793 (f2 q), (aux_sym_970 _ _).trans_ne (aux_sym_2616 q)⟩) sp (aux_sym_9065 2 le_rfl) id rfl hy (aux_sym_6283 2 (by omega))
  obtain rfl : y' = fun j => (y j : ℂ) := e'
  have h_step_42940 := (aux_decl_324 (B 59)).trans (aux_sym_1895 1 59 60 le_rfl)
  have h_step_25666 := (aux_decl_324 (B 65)).trans (aux_sym_1895 1 65 66 le_rfl)
  obtain ⟨x, hx, ex, aux_sym_1377⟩ := (aux_sym_1102.mono (aux_le_lem_6523 (show 8 ≤ 60 by omega) R)).ext eq (B 60) (aux_sym_9065 60 (by omega))
    (P := fun o : Option (Option L) => o.elim a₂ fun o => o.elim b₂ fun q =>
      map (algebraMap ℤ ℂ) (rename (fun o : Option _ => o.elim q (π ∘ I)) (pderiv none (Q q))))
    (Option.rec ⟨p2, fun u => aux_sym_6544 (Ideal.mul_mem_right _ _ (aux_sym_1168 p2 u))⟩ (Option.rec ⟨aux_sym_838, fun u => aux_sym_6544 (Ideal.mul_mem_left _ _ (aux_sym_1168 aux_sym_838 u))⟩
      fun q => ⟨of_mvpoly_lem_194 (mvpoly_lem_186 (B 8) s1 aux_sym_7098 (aux_sym_1323 q) _ _) (aux_sym_1895 1 8 60 (by omega)), ((aux_sym_970 _ _).trans (aeval_of_mvpoly_option_lem_5 ξ q _)).trans_ne (aux_sym_4257 q)⟩)) sp
    (by have := aux_sym_9065 59 (by omega); have := K.P.aux_sym_105 (B 59) (k := 2); rw [Fintype.card_option, Fintype.card_option]; omega)
    π rfl hy (aux_sym_6283 60 (by omega))
  have aux_sym_9900 : ∀ q, x q ∈ k := fun q => by
    have := aeval_eq_zero_of_mvpoly_lem_7 hx (X q * rename π (fb q) - rename π (fa q)) (by
      rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename]; exact sub_eq_zero.2 (aux_sym_9157 q))
    rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename, ex, sub_eq_zero] at this
    rw [eq_div_of_mul_eq ((aux_sym_970 _ _).symm.trans_ne (u1 q)) this, ← aux_sym_10749, ← aux_sym_10749]
    exact div_mem (Subtype.prop _) (Subtype.prop _)
  obtain ⟨Y, rfl⟩ : ∃ Y : L → k, x = fun q => (Y q : ℂ) := ⟨fun q => ⟨_, aux_sym_9900 q⟩, rfl⟩
  obtain rfl : y = Y ∘ π := funext fun c => Subtype.ext (congrFun ex c).symm
  obtain ⟨z, hz'⟩ : ∃ z : k, (z : ℂ) = eval (fun q => (Y q : ℂ)) a₂ / eval (fun q => (Y q : ℂ)) b₂ :=
    ⟨⟨_, div_mem (eval_mem (fun i _ => hk _ (p2.2 i)) aux_sym_9900) (eval_mem (fun i _ => hk _ (aux_sym_838.2 i)) aux_sym_9900)⟩, rfl⟩
  refine (top h0 (aux_sym_8265 aux_sym_9137 hn) (I := π ∘ I) (a := m * t + E) (m := A 1 (A 60 R)) S hL.ge (fun c => π (J c)) u0 hx
    (fun a => (hI a).imp fun c => congrArg π) (fun q => ⟨of_mvpoly_lem_247 (aux_sym_1323 q) (aux_le_lem_6523 (show 8 ≤ 66 by omega) R), aux_sym_1492 q, fun c => aux_sym_1377 (some (some q))
      ((aux_sym_970 _ _).trans ((aux_sym_10749 Y _).symm.trans (congrArg Subtype.val ((aeval_of_mvpoly_option_lem_5 Y q _).trans c))))⟩)
    (mul_ne_zero (Nat.cast_ne_zero.2 (A 60 R).factorial_ne_zero) (show z ≠ 0 from fun c => div_ne_zero (aux_sym_1377 none) (aux_sym_1377 (some none))
      (hz'.symm.trans (congrArg Subtype.val c)))) ht (B 66) (by
        have := aux_sym_9065 65 (by omega); have := aux_sym_1895 1 60 65 (by omega); have := aux_le_lem_2368 65 R; have := aux_le_lem_6523 (show 1 ≤ 65 by omega) R; omega)
    (aux_lem_27666 ind (aux_sym_1895 4 66 70 le_rfl)) fun v τ t0 aux_sym_6589 x' x₁ c p q o hp hq => ?_).trans_eq (by rw [aux_eq_lem_9196])
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := hQ ⟨(_, π (J c), p, q), (hz _ x' x₁ c p q o hp hq).imp fun _ => aux_sym_79 pr aux_sym_3389 (by
    convert Ideal.mul_mem_right (G (∅, π (J c), p, q)) _ e1 using 1
    simp only [G]; ring)⟩
  have := aux_sym_3055.2 _ hx (show eval _ b₂ ≠ 0 from aux_sym_1377 (some none))
  simp only [G, map_mul, map_pow, eval_X] at this
  rw [mul_div_right_comm, ← hz'] at this
  rw [mul_assoc]
  refine aux_sym_1303 k {q | v (Y q) ≤ 1} _ W v τ (fun q => Y q.1) _ (B 60) ((Fintype.card_subtype_le _).trans (aux_sym_9065 60 (by omega))) hk aux_sym_3055.1 (aux_sym_2416.trans aux_sym_5359)
    (fun i => of_mvpoly_lem_194 (aux_sym_9490 i) aux_sym_5359) t0 aux_sym_6589 (fun q => q.2) ?_
  push_cast
  exact this
theorem aux_lem_22971 (h0 : aux_sym_2832.aux_sym_7288.auxDef_6) (p1 : aux_sym_9078.F.aux_sym_918) (s1 : aux_sym_9078.aux_sym_3096.aux_sym_918) (aux_sym_7098 : aux_sym_9078.aux_sym_3096.aux_sym_7320) : auxDef_4029 :=
  aux_sym_5449 h0 p1 s1 aux_sym_7098 aux_sym_6671.Z.A.aux_decl_349 aux_sym_6671.Z.A.aux_lem_27601 aux_sym_6671.Z.A.aux_lem_28125 AuxNs2503.aux_sym_7911
end aux_sym_4729.Z.AuxNs2199
