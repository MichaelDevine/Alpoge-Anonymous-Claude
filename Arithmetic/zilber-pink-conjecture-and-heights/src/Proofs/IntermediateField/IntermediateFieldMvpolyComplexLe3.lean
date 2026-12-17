import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixFinrank40
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq27
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff9
import Proofs.General.AuxLemmas552
import Proofs.MvPolynomial.MvpolyIdealSubfield
import Proofs.MvPolynomial.MvpolyPolySubmoduleMem
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq2
import Proofs.Scheme.SchemeIntermediateFieldNumberField5
import Proofs.MvPolynomial.MvpolyPolyMatrix54
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.U.AuxStruct4
open aux_sym_6671 aux_sym_6671.AuxStruct54 MvPolynomial Finset aux_sym_3620.U.AuxNs6788
open aux_sym_3620 (AuxNs6792 AuxNs781)
open AuxNs893 (AuxNs6861)

theorem aux_le_lem_8857 (k x : ℕ) : aux_sym_3620.aux_sym_8248 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, aux_sym_3620.aux_eq_lem_13993, pow_add]
    have h1 : 2 ^ aux_sym_3620.aux_sym_8248 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega

theorem aux_le_lem_7175 (R : ℕ) : aux_sym_3620.E 1 R ≤ ack 6 R := by
  show aux_sym_3620.aux_sym_8248 R R ≤ ack 6 R
  exact (aux_le_lem_8857 R R).trans ((ack_mono_right 4 (show R + R ≤ ack 2 R by rw [ack_two]; omega)).trans
    (ack_ack_lt_ack_max_add_two 4 2 R).le)

theorem of_complex_lem_342 {A κ : Type} {θ : A → κ → ℂ} {w ω : ℕ} {W : Set A} (h : aux_sym_3620.U.AuxNs6788.aux_sym_6401 θ w ω W) : AuxNs6861 θ w ω W := fun c =>
  let ⟨_, P, p1, p2, ⟨⟨k, aux_sym_5336, aux_sym_5555⟩, aux_sym_838⟩, aux_sym_2364⟩ := h c; ⟨P, p2, ⟨⟨k, aux_sym_5336.trans (Nat.cast_le.1 p1), aux_sym_5555⟩, aux_sym_838⟩, aux_sym_2364⟩

theorem aux_le_lem_9839 {f : ℕ → ℕ} (f1 : Monotone f) (aux_sym_9634 : ∀ x, aux_sym_3620.E 1 x ≤ f x) :
    ∀ k y, (fun e => aux_sym_3620.E 1 (f e))^[k] y ≤ f^[2 * k] y := by
  intro k y
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact (aux_sym_9634 _).trans (f1 (f1 ih))

theorem aux_lem_14022 (hX : ∀ (D : AuxStruct54) (C : D.AuxNs171), aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 (C.θ 3)) D.X) : AuxNs6788 := by
  rintro D C b f hb hr hd f1 aux_sym_1305 aux_sym_8905 δ V ⟨𝒢, g1, hV⟩
  have hM : aux_sym_9078.F.AuxNs400 D.X (C.θ 3) (C.𝒯 3) := (C.base 3 (by norm_num) (by norm_num)).1.model
  have fx : aux_sym_3620.aux_sym_4831 := aux_sym_3620.aux_decl_371
  have hb' : aux_sym_3620.aux_sym_6058 b := hb
  have hn : Fintype.card (Fin (C.r 3)) ≤ b := by simpa using hr
  have hE := AuxNs893.A.card_lem_120 fx hM (hX D C) (Nat.add_le_add_right hn 2) (AuxNs893.A.AuxNs6861.mono hd (Nat.le_add_right b 2))
  have aux_sym_8407 : (b + 2) ^ AuxNs893.A.aux_sym_2730 (Fintype.card (Fin (C.r 3))) + 1 ≤ aux_sym_3620.E 1 b :=
    aux_sym_3620.aux_sym_10407 hb' (aux_sym_3620.Le.add (aux_sym_3620.Le.pow (aux_sym_3620.Le.add (.aux_decl_256 le_rfl) .aux_sym_373)
      (aux_sym_3620.Le.mul (aux_sym_3620.Le.pow .aux_sym_373 (aux_sym_3620.Le.mul (aux_sym_3620.Le.add (.aux_decl_256 hn) .aux_sym_373) (aux_sym_3620.Le.add (.aux_decl_256 hn) .aux_sym_373)))
        (aux_sym_3620.Le.pow (aux_sym_3620.Le.add (.aux_decl_256 hn) .aux_sym_373) .aux_sym_373))) .aux_sym_373)
  generalize (b + 2) ^ AuxNs893.A.aux_sym_2730 (Fintype.card (Fin (C.r 3))) = b₀ at hE aux_sym_8407
  have e : Fin (C.r 3) ≃ Fin (C.r 3) := Equiv.refl _
  have hn' : C.r 3 ≤ b := hr
  have f2 : ∀ x, x ≤ f x := fun x => (lt_ack_right 6 x).le.trans (aux_sym_1305 x)
  have aux_sym_9634 : ∀ x, aux_sym_3620.E 1 x ≤ f x := fun x => (aux_le_lem_7175 x).trans (aux_sym_1305 x)
  have x1 : δ + b ≤ aux_sym_3620.E 1 (δ + b) := aux_sym_3620.aux_le_lem_6896 1 (δ + b)
  have aux_sym_9368 : b₀ + 1 ≤ aux_sym_3620.E 1 (δ + b) := aux_sym_8407.trans (aux_sym_3620.aux_le_lem_7464 1 (Nat.le_add_left b δ))
  have aux_sym_3389 : 65536 ≤ b := hb
  generalize hx₀ : aux_sym_3620.E 1 (δ + b) = x₀ at x1 aux_sym_9368
  have u := aux_sym_3620.U.AuxNs6788.aux_sym_373 (n := C.r 3) hb' hn' f1 f2 (show b ≤ x₀ by omega)
  have sY : ∀ W, aux_sym_9078.F.auxDef_1201 D.X (aux_sym_9078.F.aux_sym_4243 (C.θ 3)) D.aux_sym_1043 V W → W ⊆ D.X := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun W (h : aux_sym_9078.F.auxDef_1201 D.X (aux_sym_9078.F.aux_sym_4243 (C.θ 3)) D.aux_sym_1043 V W) => aux_sym_3620.U.AuxNs6788.aux_decl_194 fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f d → 1 ≤ d →
      (∀ W, aux_sym_9078.F.auxDef_1201 D.X (aux_sym_9078.F.aux_sym_4243 (C.θ 3)) D.aux_sym_1043 V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin (C.r 3)) ℂ), Fs.card ≤ f d ∧ (∀ F ∈ Fs, AuxNs3786.aux_sym_7508 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f d)
        univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | aux_sym_9078.F.auxDef_1201 D.X (aux_sym_9078.F.aux_sym_4243 (C.θ 3)) D.aux_sym_1043 V W}, p < r → ∃ F ∈ Fs, F ∈ r :=
    fun {d p} G a1 a2 a3 aux_sym_6438 =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, aux_sym_6438 W h l⟩⟩
  obtain ⟨t1, t2, aux_sym_9222⟩ := AuxNs3786.aux_lem_14579 (AuxNs3786.aux_lem_3640 AuxNs3786.AuxNs1677 AuxNs3786.AuxNs3448) (C.r 3) x₀ ⊤ f
    (q '' {W | aux_sym_9078.F.auxDef_1201 D.X (aux_sym_9078.F.aux_sym_4243 (C.θ 3)) D.aux_sym_1043 V W}) (by omega) (by omega) f1 f2 (Set.forall_mem_image.2 aux_sym_1323)
    fun d p hd hp hR => by
      by_cases ex : ∃ W, aux_sym_9078.F.auxDef_1201 D.X (aux_sym_9078.F.aux_sym_4243 (C.θ 3)) D.aux_sym_1043 V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, aux_sym_3055, aux_sym_2416⟩ := ex
      obtain ⟨τ, hτ⟩ := aux_sym_3055.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := aux_sym_3620.U.AuxNs6788.aux_sym_118 fx hM hE (show b₀ + 1 ≤ d by omega) e hp hR hτ (sY _ aux_sym_3055 hτ) aux_sym_2416.le
        (aux_sym_4257 _ aux_sym_3055)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (aux_sym_1492 W h) (aux_sym_4257 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, aux_sym_5336, aux_sym_5555⟩, -⟩, ⟨σ, s1, s2⟩, aux_sym_7098⟩ := aux_sym_8905 d V' v1 (of_complex_lem_342 v3)
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k aux_sym_5555).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (aux_sym_5555.totalDegree_le.trans aux_sym_5336)) (by omega) fun W h l => (aux_sym_4257 W h Θ k aux_sym_5555).2 ?_
        have c1 : W ⊆ V' := aux_sym_3620.U.AuxNs6788.of_complex_lem_571 v1.1 h.1.1 fun Q k a b => (aux_sym_4257 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine aux_sym_7098 W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (aux_sym_3620.U.AuxNs6788.aux_sym_8340 (aux_sym_1492 W h) (aux_sym_4257 W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, aux_sym_5555⟩, -⟩ := g1 P a
        exact (v2 P k aux_sym_5555).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, aux_sym_5336, aux_sym_5555⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (aux_sym_5555.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (aux_sym_4257 W h P k aux_sym_5555).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 (C.θ 3)) W → aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 (C.θ 3)) W' →
      aux_sym_3620.U.AuxNs6788.AuxNs346 (C.θ 3) e r W → aux_sym_3620.U.AuxNs6788.AuxNs346 (C.θ 3) e r W' → W = W' := fun a b c d =>
    (aux_sym_3620.U.AuxNs6788.of_complex_lem_571 b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (aux_sym_3620.U.AuxNs6788.of_complex_lem_571 a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | aux_sym_9078.F.auxDef_1201 D.X (aux_sym_9078.F.aux_sym_4243 (C.θ 3)) D.aux_sym_1043 V W} := fun W h W' h' z =>
    eq h.1 h'.1 (aux_sym_4257 W h) (z ▸ aux_sym_4257 W' h')
  have aux_sym_8753 : x₀ ≤ (fun e => aux_sym_3620.E 1 (f e))^[b + 2] x₀ :=
    Function.monotone_iterate_of_id_le (f := fun e => aux_sym_3620.E 1 (f e))
    (fun e => (f2 e).trans (aux_sym_3620.aux_le_lem_6896 1 _)) (Nat.zero_le (b + 2)) x₀
  have aux_sym_10939 : (fun e => aux_sym_3620.E 1 (f e))^[b + 2] x₀ ≤ f^[3 * b + 9] (δ + b) := by
    have h4 : x₀ ≤ f (δ + b) := by rw [← hx₀]; exact aux_sym_9634 _
    refine ((aux_le_lem_9839 f1 aux_sym_9634 (b + 2) x₀).trans ((f1.iterate _) h4)).trans ?_
    rw [← Function.iterate_succ_apply f]
    exact Function.monotone_iterate_of_id_le f2 (by omega) (δ + b)
  generalize h_step_54887 : (fun e => aux_sym_3620.E 1 (f e))^[b + 2] x₀ = ω at u aux_sym_8753 aux_sym_10939
  refine ⟨t1.of_finite_image inj, ?_, fun W h => ?_⟩
  · have := (inj.ncard_image.ge.trans t2).trans (u.trans aux_sym_10939)
    exact_mod_cast this
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := aux_sym_3620.U.AuxNs6788.aux_sym_118 fx hM hE (show b₀ + 1 ≤ ω by omega) e (aux_sym_1323 W h) (AuxNs3786.R.of_mvpoly_ideal_lem_37
    ((Nat.le_self_pow (by positivity) _).trans u) (aux_sym_9222 _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (aux_sym_4257 W h)
  · exact absurd (a3 _ W (sY W h) (aux_sym_1492 W h) (aux_sym_4257 W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (aux_sym_4257 W h) v2
    intro c
    obtain ⟨e', P, p1, p2, aux_sym_838, aux_sym_2364⟩ := v3 c
    exact ⟨e', P, p1.trans (by exact_mod_cast aux_sym_10939), p2, aux_sym_838, aux_sym_2364⟩

theorem aux_lem_9819 (al : aux_sym_6671.auxDef_9491) (lv : aux_sym_6671.F.aux_sym_3085) (D : AuxStruct54) (C : D.AuxNs171) :
    aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 (C.θ 3)) D.X := by
  obtain ⟨B, -⟩ := C.base 3 (by norm_num) (by norm_num)
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 ⊤ D.y₀) = D.X := by
    refine Set.Subset.antisymm ?_ fun x h => aux_sym_6671.aux_sym_122.subset_of_subgroup_lem_4 _ _ ⟨h, aux_sym_6671.L.aux_lem_29828⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    exact aux_sym_6671.aux_sym_122.aux_sym_7798 (((lv D 3).1 γ).1 a).1 b.1
  have h := (al D 3 _ _ _ (by norm_num) (by norm_num) B ⊤ D.y₀
    (aux_sym_6671.L.aux_lem_4423 ⟨x0, fun _ _ _ _ => trivial, aux_sym_6671.L.aux_lem_29828⟩)).1
  rwa [e] at h

theorem aux_lem_8574 (al : aux_sym_6671.auxDef_9491) (lv : aux_sym_6671.F.aux_sym_3085) : AuxNs6788 := aux_lem_14022 (aux_lem_9819 al lv)

end aux_sym_4729.U.AuxStruct4
