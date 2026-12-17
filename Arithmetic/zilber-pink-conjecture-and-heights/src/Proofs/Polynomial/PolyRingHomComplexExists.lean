import Proofs.Matrix.MatrixRingHomComplex14
import Proofs.Complex.ComplexLe4
import Proofs.Scheme.SchemeNumberFieldMvpoly10
import Proofs.Matrix.MatrixSubmoduleLinearMapEq27
import Proofs.General.AuxLeLemmas198

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AuxNs1671.AuxNs6376
open aux_sym_6671 aux_sym_6671.aux_sym_2902 AuxNs6218
open aux_sym_9078 (aux_sym_5591 aux_sym_3628)
open aux_sym_9078.F (AuxNs39)
open aux_sym_4729 (aux_sym_1701 AuxStruct114)
variable {F : ℕ → ℕ} {S : aux_sym_10109} {g M R n : ℕ}

theorem aux_lem_436 (a : AuxStruct182) (y : AuxStruct119) {c 𝒯 r} {𝔲 : aux_sym_2832.Sub r} (hg : aux_sym_2832.aux_sym_8606 g M c 𝒯) (aux_sym_9946 : 3 ∣ M) (𝒟 : aux_sym_2832.AuxNs462 g r M 𝔲) (B : AuxNs6218 g)
    {σ : ℂ ≃+* ℂ} (s1 : σ (aux_sym_9078.aux_sym_9820 M) = aux_sym_9078.aux_sym_9820 M) (s2 : σ ((S.C B.D).ζ M) = (S.C B.D).ζ M) (aux_sym_7098 : σ ((S.C B.E).ζ 3) = (S.C B.E).ζ 3)
    (x : B.P r) (hx : x ∈ B.X r) : (∃ x', AuxNs39 (B.X r) (AuxNs6218.aux_sym_2838 𝒟.θ ((S.C B.D).θ M)) σ x x') ∧
      ∀ x', AuxNs39 (B.X r) (AuxNs6218.aux_sym_2838 𝒟.θ ((S.C B.D).θ M)) σ x x' → ∃ u, (S.C B.E).AuxNs1714 σ (B.aux_decl_311 x) (B.aux_decl_311 x') u := by
  have M0 := hg.aux_sym_5190.1
  obtain ⟨aux_sym_10261, -⟩ := (S.C B.D).base M M0 aux_sym_9946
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
  obtain ⟨z', aux_sym_8753, aux_sym_3185, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl aux_sym_7098).1 (B.aux_decl_311 x) (aux_lem_4089 hx)
  have aux_sym_8362 := ((y.m0 _ (auxDef_13783 (S.C B.D)) σ _ _ u m).2.2.1 δ (aux_sym_10111 aux_sym_9946 aux_sym_8244)).1
  rw [← e'] at aux_sym_8362
  exact aux_decl_100 y B.aux_sym_10405 (P := auxDef_13783 (S.C B.E)) (y.aux_sym_6886 g _ _ _ B.aux_sym_10830 aux_sym_9788 t1 _ _) (y.pc _ _ _ (S.C B.D)) aux_sym_1112 aux_sym_8362 aux_sym_3185
theorem aux_sym_862 (h : AuxNs893.AuxNs34 n g M) : 3 ∣ M :=
  (Nat.dvd_factorial three_pos (le_trans (by omega) (aux_sym_3620.aux_le_lem_6896 n (g + 65536)))).trans h.2
theorem aux_lem_1358 (h : 0 < M) : aux_sym_1701 (2 * M ^ 2) (aux_sym_9078.aux_sym_9820 M) := by
  have p : 0 < 2 * M ^ 2 := by positivity
  refine ⟨_, Polynomial.X_pow_sub_C_ne_zero p 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · refine le_trans ?_ (Int.ofNat_le.2 p)
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp
  · have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_eq_zero, aux_sym_9078.aux_sym_9820, aux_sym_9078.ex, ← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast; field_simp
variable (aux_sym_8744 : AuxStruct114 F) (nm : aux_sym_4729.AuxNs3439 F S)
include aux_sym_8744 nm
theorem aux_lem_9281 (lv : AuxNs893.AuxNs34 n g M) {i : aux_sym_6119 g M} (h : AuxNs5875.aux_sym_9622 i R) :
    ∀ z ∈ ({aux_sym_9078.aux_sym_9820 M, (S.C i.B.D).ζ M, (S.C i.B.E).ζ 3} : Set ℂ), aux_sym_1701 (F R) z := by
  have b := h.2.1.1
  have l := (aux_sym_3620.aux_le_lem_6896 95 M).trans h.1.1.1
  rintro _ (rfl | rfl | rfl)
  · exact AuxNs5875.aux_lem_27089 (aux_lem_1358 lv.1) ((aux_sym_4729.AuxNs4961.aux_sym_255 b (aux_sym_4729.AuxNs4961.aux_sym_2745 b (by decide)) (aux_sym_4729.AuxNs4961.aux_sym_9569 (j := 7) b (aux_sym_4729.AuxNs4961.aux_sym_151 l)
      (aux_sym_4729.AuxNs4961.aux_sym_2745 b (by decide)))).trans (aux_sym_8744.le R))
  · exact (nm.nm _ M R h.2.1 ⟨lv.1, aux_sym_862 lv, l⟩).ζ
  · exact (nm.nm _ 3 R h.2.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩).ζ
theorem aux_lem_17603 (a : AuxStruct182) (y : AuxStruct119) (aux_sym_1573 : aux_sym_2832.auxDef_13305 8) : AuxNs5875.ringHomComplexDef_37 F S := fun g M lv i _ R h σ s x x' c => by
  obtain ⟨_, _, hg⟩ := aux_sym_1573 g M lv
  have k := fun z u => s z (aux_lem_9281 aux_sym_8744 nm lv h z u)
  exact (aux_lem_436 a y hg (aux_sym_862 lv) i.𝒟 i.B (k _ (.inl rfl)) (k _ (.inr (.inl rfl))) (k _ (.inr (.inr rfl))) x c.1).2 x' c
theorem aux_lem_8799 (a : AuxStruct182) (y : AuxStruct119) (aux_sym_1573 : aux_sym_2832.auxDef_13305 8) : AuxNs5875.ringHomComplexDef_37 (aux_sym_4729.aux_sym_8270 F) S := fun g M lv i f R h σ s =>
  aux_lem_17603 aux_sym_8744 nm a y aux_sym_1573 g M lv i f R h σ fun z u => s z (AuxNs5875.aux_lem_27089 u (AuxNs5875.aux_le_lem_8743 (m := 1) (n := 99) aux_sym_8744 (by norm_num) R))
theorem aux_exists_lem_549 (a : AuxStruct182) (y : AuxStruct119) (aux_sym_4629 : finrankDef_51) (l1 : finrankDef_40) (fl : aux_sym_4729.K.auxDef_9620) (aux_sym_1573 : aux_sym_2832.auxDef_13305 n) (al : AuxNs5269.auxDef_11638 n)
    (lv : AuxNs893.AuxNs34 n g M) {i : aux_sym_6119 g M} (f : aux_sym_4940 S i) : ∃ f' : aux_sym_4940 S i, ∀ R, AuxNs5875.aux_sym_9622 i R → aux_sym_1701 (F (F R)) f'.ζ := by
  classical
  by_cases ex : ∃ R, AuxNs5875.aux_sym_9622 i R
  swap
  · exact ⟨f, fun R h => (ex ⟨R, h⟩).elim⟩
  have h := Nat.find_spec ex
  obtain ⟨-, -, ζ, aux_sym_7014, aux_sym_619, -, aux_sym_2634, -⟩ := fl _ _ (h.2.1.1.trans (AuxNs5875.aux_lt_lem_777 aux_sym_8744 _).le) (aux_lem_9281 aux_sym_8744 nm lv h)
  refine ⟨⟨f.𝒯, ζ, f.model, ⟨f.spec.1, f.spec.2, f.spec.3, fun σ s p hp => ?_, f.spec.5⟩, (aux_sym_619.tower_top (A := ℚ)).isAlgebraic,
    f.orbit, f.arith⟩, fun R u => AuxNs5875.aux_lem_27089 aux_sym_7014 (((AuxNs5875.aux_le_lem_6523 (by norm_num) _).trans (aux_sym_8744.le _)).trans
      (aux_sym_8744.mono (aux_sym_8744.mono (Nat.find_min' ex u))))⟩
  have k : ∀ z ∈ ({aux_sym_9078.aux_sym_9820 M, (S.C i.B.D).ζ M, (S.C i.B.E).ζ 3} : Set ℂ), σ z = z := fun z u => by
    obtain ⟨q, -, -, rfl⟩ := aux_sym_2634 z u
    exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom ζ q).symm.trans (congrArg (Polynomial.aeval · q) s)
  obtain ⟨r, 𝔲, 𝒟, B⟩ := i
  obtain ⟨_, _, hg⟩ := aux_sym_1573 g M lv
  have aux_sym_9946 := aux_sym_862 lv
  replace al := al g M lv r 𝔲 𝒟 aux_sym_9946 B _ _ _ ((S.C B.D).base M lv.1 aux_sym_9946).1
  obtain ⟨L1, L2⟩ := l1 g r B
  replace L1 := L1 𝔲 𝒟.symm
  have no : ∀ {l : B.L r} {p}, AuxNs6218.aux_sym_7570 l p → AuxNs6218.aux_sym_5787 l p := fun h => ((L2 _ _).1 h).1
  obtain ⟨T, u, m, c1⟩ := a.b.aux_sym_1388 g r M lv.1 hg.aux_sym_7594 σ (k _ (.inl rfl)) p.1 hp.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ lv.1 aux_sym_9946 (k _ (.inr (.inl rfl)))
  obtain ⟨q, v, m', c2⟩ := e1 p.2 hp.2
  have c0 := of_complex_lem_422 𝒟 (p := p) (p' := (T, q)) c1 (e2 _ _ _ m' c2)
  obtain ⟨w, n⟩ := (aux_lem_436 a y hg aux_sym_9946 𝒟 B (k _ (.inl rfl)) (k _ (.inr (.inl rfl))) (k _ (.inr (.inr rfl))) p hp).2 _ c0
  have aux_sym_5336 := (L1 p hp).2.2.2
  have aux_sym_5555 := (L1 _ c0.2.1).2.2.2
  rw [(a.b.fld_2635 g r σ _ _ u 𝔲 m 𝒟.symm).1, (a.G.conj g σ _ _ _ m.pure).1, (aux_sym_4629 S B.E σ _ _ w n).1, ← aux_sym_5336] at aux_sym_5555
  exact ⟨_, c0, Nat.add_right_cancel ((al _ _ (no (L1 _ c0.2.1).1) le_sup_right).2.trans ((Nat.add_right_cancel aux_sym_5555).trans
    (al _ p (no (L1 p hp).1) le_sup_right).2.symm))⟩
end AuxNs1671.AuxNs6376
