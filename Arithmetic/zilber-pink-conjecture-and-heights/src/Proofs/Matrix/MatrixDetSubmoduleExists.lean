import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.Matrix.MatrixDetRingHomEq26

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.Q
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157
open aux_sym_6671.aux_sym_2902.AuxStruct26 (aux_eq_lem_7136 aux_lem_3805)
open aux_sym_6671.aux_sym_2902 (aux_sym_9930 aux_sym_3395 eq_of_ring_hom_lem_405 aux_sym_6933 aux_lem_4726 aux_lem_30736 aux_sym_6724 aux_sym_9260 auxDef_13783 aux_lem_419 aux_sym_10111)
open aux_sym_6671.AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 AuxNs104 aux_sym_6058 aux_decl_38 aux_sym_79 aux_sym_326 auxDef_501 auxDef_8790 aux_sym_5458)
variable {D : AuxStruct54} {p d M N j n : ℕ} {v : aux_sym_360 p} {V : ValuationSubring ℂ}
theorem aux_lem_24215 {ℱ : ℕ → ℕ} (aux_sym_2 : aux_sym_2962.aux_sym_6966) (e2 : aux_sym_2962.complexEventuallyNhdsDef_17) (aux_sym_3795 : aux_sym_2902.auxDef_306) (en : aux_sym_4729.M.aux_sym_6966 ℱ) {D : AuxStruct54} {R₀} (s₀ : aux_sym_4729.aux_sym_2788 D R₀) : ∃ E, aux_sym_1158 D E ∧ aux_sym_4729.M.aux_sym_10112 (ℱ R₀) fun _ v => aux_sym_10993 v E := by
  obtain ⟨e, aux_sym_1889, al, cm, -⟩ := aux_sym_2 D
  obtain ⟨sq, aux_sym_10896, -⟩ := e2 D e aux_sym_1889
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have aux_sym_4538 : ∀ y, r e *ᵥ aux_sym_135 y = aux_sym_135 (e *ᵥ y) := fun y => funext fun i => (Complex.ofRealHom.map_mulVec e y i).symm
  replace aux_sym_10896 : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := aux_sym_10896
  obtain ⟨k, a, Z, a1, aux_sym_7014, aux_sym_619⟩ := (en D R₀ e s₀ aux_sym_1889).2
  replace aux_sym_619 : r e = ∑ i, a i • aux_decl_38 (aux_sym_3395 (Z i)) := aux_sym_619
  refine ⟨1 - r e, ⟨fun x => ?_, by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun d α h => ?_⟩,
    aux_sym_4729.M.of_prime_lem_76 (aux_sym_4729.M.aux_lem_13018 fun i => aux_sym_4729.M.aux_mem_lem_838 (a1 i)) fun p v _ h => ⟨sub_mem (one_mem _) (by
      rw [aux_sym_619]; exact sum_mem fun i _ => iff_of_complex_lem_75.2 fun s t => mul_mem (h i) (iff_of_complex_lem_75.1 (aux_mem_lem_2054 _) s t)), fun C σ y y' u j N m aux_sym_3759 c => ?_⟩⟩
  · rw [sub_mulVec, one_mulVec, sub_eq_self]
    refine ⟨fun h => aux_eq_zero_lem_300 D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
      rw [AuxStruct54.aux_sym_905, ← aux_sym_1889.1 y t, ← aux_sym_4538, ← (aux_sym_10896 _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
    rw [← (aux_sym_10896 x).2, ← mulVec_mulVec, show (Pi.single i 1 : aux_sym_3583 D.n ℂ) = aux_sym_135 (Pi.single i 1) from
      funext fun s => by simp [aux_sym_135, Pi.single_apply, apply_ite], aux_sym_4538, zero_mulVec]
    refine Submodule.span_induction (p := fun w _ => ad D.L ℂ x *ᵥ aux_sym_135 w = 0) (fun y t => by rw [aux_eq_lem_10312, neg_eq_zero]; exact h y t)
      (by rw [show aux_sym_135 0 = 0 from funext fun _ => Complex.ofReal_zero, mulVec_zero]) (fun w w' _ _ a b => by
        rw [show aux_sym_135 (w + w') = aux_sym_135 w + aux_sym_135 w' from funext fun _ => Complex.ofReal_add _ _, mulVec_add, a, b, add_zero]) (fun c w _ a => by
        rw [show aux_sym_135 (c • w) = (c : ℂ) • aux_sym_135 w from funext fun _ => Complex.ofReal_mul _ _, mulVec_smul, a, smul_zero]) (aux_sym_1889.2 _).1
  · obtain ⟨β, -, -, b⟩ := aux_eq_lem_13270 h
    have := congrArg r (cm (aux_sym_4062 α) ⟨⟨isUnit_det_of_right_inverse ((aux_eq_lem_15563 α β).symm.trans (by rw [b]; exact aux_eq_lem_4667)),
      aux_lem_29620 (Rat.castHom ℝ) h.2.1.1⟩, h.2.1.2⟩)
    rw [map_mul, map_mul, show r (aux_sym_4062 α) = aux_decl_38 α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
    rw [mul_sub, sub_mul, this, mul_one, one_mul]
  · rw [mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_left, aux_sym_619, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (aux_sym_9049 v j) (fun _ _ => aux_sym_9049.add) complex_lem_170 fun i _ => ((aux_sym_5671 (aux_sym_9260 c (aux_lem_4726
      (aux_sym_3795 D C σ y y' u m _ (aux_sym_7014 i) N aux_sym_3759)))).aux_sym_73 (B := a i • 1) (iff_of_complex_lem_75.2 fun s t => mul_mem (h i) (iff_of_complex_lem_75.1 (one_mem _) s t))).aux_decl_157 ?_
    rw [aux_eq_lem_7136, aux_eq_lem_7136, aux_eq_lem_12289, aux_eq_lem_12289, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, one_mul, smul_sub]
end aux_sym_6671.aux_sym_3000.Q
namespace aux_sym_6671.aux_sym_3000.Q
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs64
open aux_sym_6671.aux_sym_3000.P hiding aux_sym_326
open aux_sym_6671.aux_sym_2902.AuxStruct26 (aux_eq_lem_7136 aux_lem_3805)
open aux_sym_6671.aux_sym_2902 (aux_sym_9930 aux_sym_3395 eq_of_ring_hom_lem_405 aux_sym_6933 aux_lem_4726 aux_lem_30736 aux_sym_6724 aux_sym_9260 auxDef_13783 aux_lem_419 aux_sym_10111)
open aux_sym_6671.AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 AuxNs104 aux_sym_6058 aux_decl_38 aux_sym_79 aux_sym_326 auxDef_501 auxDef_8790 aux_sym_5458)
variable {D : AuxStruct54} {p d M N j e : ℕ} {v : aux_sym_360 p} {V : ValuationSubring ℂ} {C : D.AuxNs171} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {g g' : T.G}
  {γ γ' : aux_sym_5527 D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ} {E : aux_sym_5046 D.n ℂ} {c y y' : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n}
theorem of_ring_hom_complex_lem_5 {S R} (z₀ : aux_sym_4729.M.Z S R o C 3 m) (σ : ℂ ≃+* ℂ) (f : ∀ a ∈ aux_sym_4729.M.aux_sym_10787 R, σ a = a) (x' : T.X) (k : m.AuxNs243 (aux_sym_4729.M.aux_sym_10787 R) x') : ringHomComplexDef_15 C o m x' σ :=
  ⟨fun i => f _ (k i), fun y y' u n => by
    simpa only [AuxStruct247, aux_lem_7875, Matrix.one_mul, Matrix.mul_one] using z₀.aux_sym_1274 σ y y' u f n (C.wf _ _ _ _ n).2.2.1⟩
theorem coprime_complex_eq_lem {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (inj : auxDef_3965) (aux_sym_7530 : complexListProdDef_2) (aux_sym_5026 : aux_sym_4497) (t1 : primeComplexDef_19) (aux_sym_10046 : aux_sym_4729.M.aux_sym_8862 ℱ S) (tor : aux_sym_4729.M.auxDef_11570 ℱ) (aux_sym_6360 : aux_sym_4729.M.coprimeDef_10 ℱ S) {ρ : aux_sym_9152 D 𝔱} {R}
    (aux_sym_4713 : aux_sym_4729.M.aux_sym_5292 ρ R) (z₀ : aux_sym_4729.M.Z S R o C 3 m) : ∃ x, o.pr x = D.y₀ ∧ aux_sym_4729.M.aux_sym_2741 m (ℱ R) x ∧ (aux_sym_4729.M.aux_sym_10112 (ℱ R) fun p v => AuxStruct77 m v.V p ∧ m.auxDef_5809 v.V ∧ m.aux_sym_3628 v.V x) ∧
      aux_sym_4729.M.AuxStruct50 (ℱ (ℱ (ℱ R))) fun p v => ∃ δ, aux_sym_6522 v D.y₀ 𝔱 (o.mat δ) ∧ (∀ (t : ℂˣ) I τ, auxDef_1495 m v.V (t • x) I τ → m.AuxNs243 aux_sym_4014 (t • x) →
        ∃ s Φ, aux_sym_10325 m v.V p s δ Φ (t • x) I τ) ∧ ∀ (N : ℕ) j A, N.Coprime p → auxDef_11428 v o (3 * N) j A → AuxNs34 m A → m.aux_sym_9612 v.V A := by
  have one := aux_sym_4713.1
  have := aux_sym_10862.aux_sym_78 z₀.sd.1
  obtain ⟨d, x, _, d0, aux_sym_3843, xs, h⟩ := aux_sym_10046 D 𝔱 ρ C 3 T o m R aux_sym_4713 z₀
  have r' := xs.aux_sym_138
  refine ⟨x, aux_sym_3843, xs, aux_sym_4729.M.of_prime_lem_76 (aux_sym_4729.M.aux_lem_24926 h) fun _ _ _ a => ⟨a.1, a.2.1, a.2.2.1⟩, aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_12906 (ℱ R))
    (tor D _ 𝔱 (3 * d) (ℱ (ℱ R)) (aux_sym_4713.aux_sym_8675 z₀.sd).up (by positivity) (aux_sym_10862.mul _))) (aux_sym_4729.M.aux_lem_19645 (aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_lem_24926 h) aux_sym_4729.M.aux_ne_lem_28)
      ((aux_sym_6360 D C 3 T o m R z₀).2.2 _ 𝔱 (aux_sym_4713.aux_sym_8675 z₀.sd))))) ?_⟩
  rintro p v hp ⟨⟨sp, tr⟩, ⟨⟨G, -, pt, -, h⟩, aux_sym_838⟩, aux_sym_6360⟩
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (of_complex_lem_799 ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r, R⟩ := ring_hom_exists_lem_2 G
  obtain ⟨s, Φ, φ, f1, f2⟩ := h sp v.lt κ r δ R h'
  have b := aux_sym_7530 T m m v.V p κ κ r r G G R R x s δ Φ φ f1 f2
  have k : ∀ L : List (Fin T.n), let a := (L.map fun j => ρ.e (ρ.J (j.cast o.can.2), 1)).sum
      (a ∈ aux_sym_13 𝔱 ∧ ∀ i, ∃ l : ℤ, ad D.L ℂ a *ᵥ ρ.e i = (l : ℂ) • ρ.e i) ∧ AuxNs104 v 𝔱 3 a (o.mat (L.map δ).prod) := fun L => by
    induction L with
    | nil => exact ⟨⟨zero_mem _, fun i => ⟨0, by simp [aux_eq_zero_lem_1359]⟩⟩, by
        rw [List.map_nil, List.map_nil, List.prod_nil, map_one, List.sum_nil]
        refine ⟨⟨0, by simpa using aux_lem_5485 D⟩, fun a _ => one_mulVec a, aux_lem_25646, fun y k l aux_sym_3129 a b => ?_⟩
        rw [aux_eq_zero_lem_1359, zero_mulVec, eq_comm, smul_eq_zero_iff_left aux_sym_3129, Int.cast_eq_zero] at a
        rw [aux_eq_lem_8533, one_mulVec] at b
        rw [a, ← smul_left_injective ℂ aux_sym_3129 ((one_smul ℂ y).trans b), map_one, zpow_zero]⟩
    | cons j L k =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul]
      exact ⟨⟨add_mem (ρ.tor _) k.1.1, fun i => let ⟨l, a⟩ := w (ρ.J (j.cast o.can.2)) i; let ⟨l', b⟩ := k.1.2 i
        ⟨l + l', by rw [aux_sym_5935, add_mulVec, a, b, Int.cast_add, add_smul]⟩⟩, ((t1 D _ 𝔱 one.1).2 p v 3 _ _ _ _ hp aux_sym_838
          (of_complex_lem_799 ρ.e (ρ.tor _) (w _)) (of_complex_lem_799 ρ.e k.1.1 k.1.2) (aux_lem_24265 (Dvd.intro _ rfl) (h' j)) k.2).1⟩
  have ty : aux_sym_6522 v D.y₀ 𝔱 (o.mat (List.ofFn δ).prod) := by
    have := (k (List.finRange _)).2
    rwa [← Fin.sum_univ_def, ← List.ofFn_eq_map, show ∑ i : Fin T.n, ρ.e (ρ.J (i.cast o.can.2), 1) = Complex.I • aux_sym_135 D.y₀ from
      ((finCongr o.can.2).sum_comp fun j => ρ.e (ρ.J j, 1)).trans ρ.aux_sym_1338.symm] at this
  refine ⟨_, ty, b, fun N j A c l L => ?_⟩
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 ((one_smul ℂˣ x).symm ▸ pt : m.aux_sym_3628 v.V ((1 : ℂˣ) • x))
  obtain ⟨s', Φ', B⟩ := b 1 I τ t ((one_smul ℂˣ x).symm ▸ r')
  exact aux_sym_5026 T m v.V p G _ _ _ _ _ _ A B L (aux_sym_6360 N j A _ c l ty)
theorem aux_lem_23525 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_2 : aux_sym_2962.aux_sym_6966) (e2 : aux_sym_2962.complexEventuallyNhdsDef_17) (aux_sym_3795 : aux_sym_2902.auxDef_306) (aux_sym_939 : aux_sym_7922.auxDef_3080) (inj : auxDef_3965) (aux_sym_7530 : complexListProdDef_2) (aux_sym_5026 : aux_sym_4497) (aux_sym_5006 : auxDef_1261) (t1 : primeComplexDef_19)
    (aux_sym_2537 : primeDef_125) (en : aux_sym_4729.M.aux_sym_6966 ℱ) (aux_sym_9439 : aux_sym_4729.M.AuxNs3205 ℱ S) (roots : aux_sym_4729.M.auxDef_1136 ℱ) (aux_sym_10046 : aux_sym_4729.M.aux_sym_8862 ℱ S) (tor : aux_sym_4729.M.auxDef_11570 ℱ) (aux_sym_401 : aux_sym_4729.M.AuxNs3461 ℱ) (aux_sym_6360 : aux_sym_4729.M.coprimeDef_10 ℱ S)
    (aux_sym_10799 : aux_sym_4729.M.coprimeDef_20 ℱ S) (cn : aux_sym_4729.M.primeDef_125 ℱ) : aux_sym_4729.M.auxDef_8432 (aux_sym_4729.aux_sym_8270 ℱ) S := by
  intro D C 𝔱 R one e₀ aux_sym_490
  have := aux_sym_10862.aux_sym_78 aux_sym_490.1.1
  have := aux_sym_490.1.2.1.1
  obtain ⟨ρ, aux_sym_4713⟩ := roots D 𝔱 R one aux_sym_490
  obtain ⟨T, o, m, z₀⟩ := aux_sym_9439.aux_sym_8248 e₀ aux_sym_490.1 aux_sym_4729.M.aux_sym_862
  have is := z₀.is
  obtain ⟨x, aux_sym_3843, xs, h1, h2⟩ := coprime_complex_eq_lem aux_sym_10862 inj aux_sym_7530 aux_sym_5026 t1 aux_sym_10046 tor aux_sym_6360 aux_sym_4713 z₀
  have r := xs.aux_sym_138
  have h_step_34346 : m.AuxNs243 (aux_sym_4729.M.aux_sym_10787 (ℱ (ℱ R))) x := xs.aux_sym_1352
  have fx := of_ring_hom_complex_lem_5 (R := (ℱ (ℱ R))) z₀.up
  obtain ⟨E, P, h3⟩ := aux_lem_24215 aux_sym_2 e2 aux_sym_3795 en aux_sym_490.1
  have h := aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_lem_22987 h1 h3) (aux_sym_4729.M.aux_lem_22987 (aux_sym_401.aux_decl_371 (ℱ (ℱ R))) aux_sym_4729.M.aux_ne_lem_28)) (aux_sym_4729.M.aux_lem_22987 (aux_sym_6360 D C 3 T o m _ z₀).2.1 (aux_sym_10799 D C 3 T o m _ z₀))
  choose N₀ aux_sym_3759 cm using fun g : T.G => aux_sym_2537 D 3 _ three_pos dvd_rfl (aux_sym_9982 m m g).factorial_pos one.2.1
  obtain ⟨N₁, _, aux_sym_10678, c1⟩ := cn D 3 R aux_sym_490.1 aux_sym_4729.M.aux_sym_862 one.2.1
  have aux_sym_7635 : (aux_sym_9982 m m 1).factorial = 1 := by
    rw [aux_sym_9982, map_one, show m.Γ.comap (1 : MulAut T.G).toMonoidHom = m.Γ from rfl, Subgroup.relIndex_self]; rfl
  rw [← aux_sym_3843] at h2 ⊢
  refine ⟨aux_sym_4729.M.of_prime_lem_76 (aux_sym_4729.M.aux_lem_22987 h (aux_sym_4729.M.aux_lem_24926 (aux_sym_4729.M.aux_mem_lem_972 aux_sym_10862 (ℱ R) D.n aux_sym_10678))) ?_, aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_19645 h) (aux_sym_4729.M.aux_lem_18178 h2 (aux_sym_4729.M.aux_lem_12906 (ℱ (ℱ R))))) ?_⟩
  · rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, aux_sym_838⟩, aux_sym_6360, mk⟩, al⟩ M a σ u F n
    obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
    obtain ⟨u', wf, -⟩ := (aux_lem_419 D (auxDef_13783 C) σ _ _ u n).1
    obtain ⟨A, l, L, aux_sym_9982, -⟩ := aux_sym_6360 _ 0 (coprime_of_prime_lem hp (aux_lem_24486 a al))
    have := (c1 p v 0 _ 0 _ u u' hp (by simp) (by simpa using aux_lem_5485 D) (by rw [map_one]; exact aux_lem_25646) aux_sym_838 wf (aux_sym_3795 D C σ _ _ u n)).1 M a.1
      (aux_sym_7635.subst (motive := fun e => aux_sym_8668 v 3 e (M * N₁) 0 (o.mat 1) u) <| aux_lem_8405 P i aux_sym_5006 is G cp mk (aux_lem_26791 inj G t r) (by simpa using F) (fx σ (f σ (.inl F)) x h_step_34346) n (coprime_of_prime_lem hp (aux_lem_24486 a al)) l L
        (aux_sym_939 T m v.V p G A L (aux_sym_9982 rfl (aux_lem_24486 a al))))
    exact ⟨by simpa using this, aux_sym_1308 (n := D.n) ▸ aux_sym_1396 P i⟩
  rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, aux_sym_838⟩, aux_sym_6360, mk⟩, ⟨δ, ty, b, aux_sym_4369⟩, sp⟩ M j a
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
  have key : ∀ e s g Φ k, aux_sym_10325 m v.V (p ^ e) s g Φ x I τ → aux_sym_10430 D D (p ^ k) (o.mat g) → Eqv p 3 (o.mat g) 1 →
      (∀ σ, aux_sym_3981 v.V (p ^ e) σ → ∀ a ∈ aux_sym_4729.M.aux_sym_10787 (ℱ (ℱ R)), σ a = a) → aux_sym_491 v C (o.pr x) (p ^ e) (o.mat g) M j := fun e s g Φ k B hk ev f σ u F n => by
    obtain ⟨u', wf, -⟩ := (aux_lem_419 D (auxDef_13783 C) σ _ _ u n).1
    obtain ⟨w, N₁, n1, aux_sym_6544⟩ := Nat.exists_eq_pow_mul_and_not_dvd (aux_sym_3759 g).ne' p hp.ne_one
    have c : ∀ (N : ℕ) j, N.Coprime p → aux_sym_8668 v 3 (aux_sym_9982 m m g).factorial N j (o.mat g) u := fun N j c =>
      let ⟨A, l, L, _⟩ := aux_sym_6360 N j c; aux_lem_8405 P i aux_sym_5006 is G cp mk B F (fx σ (f σ F) x h_step_34346) n c l L (aux_sym_4369 N j A c l L)
    have := cm g p v w N₁ k _ u u' hp aux_sym_6544 hk ev aux_sym_838 wf (aux_sym_3795 D C σ _ _ u n)
    exact (iff_of_prime_lem_12 P i hp (lt_of_prime_coprime_lem hp a) (aux_sym_6375 n)).2 ⟨this.1 M (lt_of_prime_coprime_lem hp a) (c _ 0 (a.mul_left ((hp.coprime_iff_not_dvd.2 n1).symm))),
      this.2 (fun j => c 1 j (Nat.coprime_one_left p)) j⟩
  have aux_sym_5270 := key 0 _ _ _ 0 (aux_lem_26791 inj G t r) (by simpa using aux_lem_5485 D) (by rw [map_one]; exact aux_lem_25646) fun σ F =>
    f σ (.inl (by simpa using F))
  refine ⟨by simpa using aux_sym_5270, fun δ' ty' => ?_⟩
  have cc := t1 D _ 𝔱 (aux_sym_3843 ▸ one.1 : aux_sym_6058 D (o.pr x) 𝔱)
  obtain rfl := (cc.2 p v 3 _ _ _ _ hp aux_sym_838 cc.1 cc.1 ty ty').2 dvd_rfl rfl
  obtain ⟨s, Φ, B⟩ := b 1 I τ (by rwa [one_smul]) (by rwa [one_smul])
  simpa using key 1 s δ Φ _ (by simpa using B) ty.1.choose_spec ty.2.2.1 fun σ F => f σ (.inr ⟨sp, by simpa using F⟩)
end aux_sym_6671.aux_sym_3000.Q
namespace aux_sym_6671.aux_sym_3000.Q
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs64
open aux_sym_6671.aux_sym_3000.P hiding aux_sym_326
open aux_sym_6671.aux_sym_2902.AuxStruct26 (aux_eq_lem_7136 aux_lem_3805)
open aux_sym_6671.aux_sym_2902 (aux_sym_9930 aux_sym_3395 eq_of_ring_hom_lem_405 aux_sym_6933 aux_lem_4726 aux_lem_30736 aux_sym_6724 aux_sym_9260 auxDef_13783 aux_lem_419 aux_sym_10111)
open aux_sym_6671.AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 AuxNs104 aux_sym_6058 aux_decl_38 aux_sym_79 aux_sym_326 auxDef_501 auxDef_8790 aux_sym_5458)
variable {D : AuxStruct54} {p d M N j e : ℕ} {v : aux_sym_360 p} {V : ValuationSubring ℂ} {C : D.AuxNs171} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {g g' : T.G}
  {γ γ' : aux_sym_5527 D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ} {E : aux_sym_5046 D.n ℂ} {c y y' : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n}
open aux_sym_6671.AuxNs6498 (AuxStruct76 AuxNs4222 AuxNs5212 aux_sym_9369)
theorem aux_exists_lem_192 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_2 : aux_sym_2962.aux_sym_6966) (e2 : aux_sym_2962.complexEventuallyNhdsDef_17) (aux_sym_3795 : aux_sym_2902.auxDef_306) (en : aux_sym_4729.M.aux_sym_6966 ℱ) (aux_sym_8675 : aux_sym_4729.M.complexDef_243 ℱ S) (aux_sym_6360 : aux_sym_4729.M.coprimeDef_10 ℱ S) (mk : aux_sym_4729.M.coprimeDef_20 ℱ S) {R}
    (z₀ : aux_sym_4729.M.Z S R o C 3 m) : ∃ E, aux_sym_4729.M.aux_sym_10112 (ℱ R) fun _ v => aux_sym_9184 C o m E v := by
  obtain ⟨-, -, is, _, _⟩ := z₀.aux_sym_6542
  have := aux_sym_10862.aux_sym_78 z₀.sd.1
  obtain ⟨E, P, h⟩ := aux_lem_24215 aux_sym_2 e2 aux_sym_3795 en z₀.sd
  exact ⟨E, aux_sym_4729.M.of_prime_lem_76 (aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_lem_22987 h (aux_sym_4729.M.aux_lem_24926 (aux_sym_4729.M.aux_mem_lem_972 aux_sym_10862 R D.n three_pos))) (aux_sym_8675 D C 3 T o m R z₀).2)
    (aux_sym_4729.M.aux_lem_22987 (aux_sym_6360 D C 3 T o m R z₀).2.1 (mk D C 3 T o m R z₀))) fun _ _ _ ⟨⟨⟨a, b⟩, c⟩, d, e⟩ =>
      ⟨is, P, a, c.1, b, e, fun N j A r s t => (c.2.2.2.2 N j A r s t).imp_right And.left, c.2.1, d⟩⟩
theorem aux_lem_8889 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_3939 : aux_sym_4729.M.AuxNs3461 ℱ) (aux_sym_3081 : aux_sym_4729.M.AuxNs3633 ℱ S) {R} (z₀ : aux_sym_4729.M.Z S R o C 3 m) (xs : aux_sym_4729.M.aux_sym_2741 m R x) (cm : D.aux_sym_3590 (o.pr x))
    (cs : aux_sym_4729.auxDef_6426 ℝ R (o.pr x)) : (aux_sym_4729.M.aux_sym_10112 (ℱ (ℱ R)) fun _ v => ∀ σ, aux_sym_3981 v.V 1 σ → ringHomComplexDef_40 C o m x σ) ∧ aux_sym_4729.M.AuxStruct50 (ℱ (ℱ R)) fun p v => ∀ σ, aux_sym_3981 v.V p σ → ringHomComplexDef_40 C o m x σ := by
  have := aux_sym_10862.aux_sym_78 z₀.sd.1
  have h_step_34346 : m.AuxNs243 (aux_sym_4729.M.aux_sym_10787 (ℱ R)) x := xs.aux_sym_1352
  have k : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ aux_sym_4729.M.aux_sym_10787 (ℱ R), σ a = a) → ringHomComplexDef_40 C o m x σ := fun σ f => by
    have a := aux_sym_3081.at z₀.eq z₀.sd z₀.aux_sym_326 cm cs σ f
    have b := of_ring_hom_complex_lem_5 z₀.up σ f
    refine ⟨a.1, a.2.1, b x h_step_34346, fun x' i q z => b x' fun l => ?_⟩
    obtain ⟨t, rfl⟩ := (o.im.2 _ _).1 q.symm
    have w := fun l => (m.aux_sym_7014 l t x).trans (congrArg (· * _) (pow_one _))
    exact (w l).symm.subst (motive := (· ∈ aux_sym_4729.M.aux_sym_10787 (ℱ R))) (mul_mem (eq_inv_of_mul_eq_one_left ((w i).symm.trans z) ▸ inv_mem (h_step_34346 i)) (h_step_34346 l))
  exact ⟨aux_sym_4729.M.of_prime_lem_76 (aux_sym_3939.aux_decl_371 (ℱ R)) fun _ _ _ f σ F => k σ (f σ (.inl F)),
    aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_19645 (aux_sym_3939.aux_decl_371 (ℱ R))) (aux_sym_4729.M.aux_lem_12906 (ℱ R))) fun _ _ _ f σ F => k σ (f.1 σ (.inr ⟨f.2, F⟩))⟩
theorem aux_lem_26076 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_2 : aux_sym_2962.aux_sym_6966) (e2 : aux_sym_2962.complexEventuallyNhdsDef_17) (aux_sym_3795 : aux_sym_2902.auxDef_306) (aux_sym_939 : aux_sym_7922.auxDef_3080) (inj : auxDef_3965) (aux_sym_5084 : auxDef_5237) (aux_sym_9282 : auxDef_1029) (aux_sym_1707 : complexDef_511) (aux_sym_1168 : aux_sym_10087) (en : aux_sym_4729.M.aux_sym_6966 ℱ)
    (al : aux_sym_4729.M.auxDef_8567 ℱ S) (aux_sym_9439 : aux_sym_4729.M.AuxNs3205 ℱ S) (aux_sym_8675 : aux_sym_4729.M.complexDef_243 ℱ S) (aux_sym_3939 : aux_sym_4729.M.AuxNs3461 ℱ) (aux_sym_3081 : aux_sym_4729.M.AuxNs3633 ℱ S) (aux_sym_6360 : aux_sym_4729.M.coprimeDef_10 ℱ S) (mk : aux_sym_4729.M.coprimeDef_20 ℱ S) (rec : aux_sym_4729.M.auxDef_3463 ℱ S)
    (aux_sym_4428 : aux_sym_4729.M.coprimeDef_26 ℱ S) (aux_sym_9957 : aux_sym_4729.M.auxDef_8135 ℱ S) : aux_sym_4729.M.coprimeDef_6 (aux_sym_4729.aux_sym_8270 ℱ) S := by
  intro D c 𝔱 R aux_sym_490
  have := aux_sym_10862.aux_sym_78 aux_sym_490.1.1
  have aux_sym_7269 := aux_sym_490.2.1
  obtain ⟨T, o, m, z₀⟩ := aux_sym_9439.aux_sym_8248 rfl aux_sym_490.1 aux_sym_4729.M.aux_sym_862
  have is := z₀.is
  obtain ⟨x, rfl, xs⟩ := (aux_sym_8675 D _ 3 T o m _ z₀).1 c (aux_sym_1168 D c 𝔱 aux_sym_7269).1 (aux_sym_4729.M.aux_lem_25768 aux_sym_490.2.2.1)
  have r := xs.aux_sym_138
  obtain ⟨E, ev⟩ := aux_exists_lem_192 aux_sym_10862 aux_sym_2 e2 aux_sym_3795 en aux_sym_8675 aux_sym_6360 mk z₀
  have h := aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_lem_22987 ev (aux_sym_4729.M.aux_lem_24926 xs.aux_sym_283)) (aux_lem_8889 aux_sym_10862 aux_sym_3939 aux_sym_3081 z₀.up xs (aux_sym_1168 D _ 𝔱 aux_sym_7269).1 (aux_sym_4729.M.aux_lem_25768 aux_sym_490.2.2.1)).1
  obtain ⟨⟨r1, r2⟩, -⟩ := rec D (S.C D) _ 𝔱 R rfl aux_sym_490
  refine ⟨aux_sym_4729.M.of_prime_lem_76 (aux_sym_4729.M.aux_lem_22987 h r1) ?_, aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 r2 (aux_sym_9957 D _ 𝔱 3 T o m _ aux_sym_490.up z₀))
    (aux_sym_4729.M.aux_lem_19645 (aux_sym_4729.M.aux_lem_22987 h (aux_sym_4729.M.aux_lem_22987 (aux_sym_4428 D _ 3 T o m _ z₀) (aux_sym_4729.M.aux_lem_22582 al rfl aux_sym_490.1))))) ?_⟩
  · rintro p v hp ⟨⟨⟨ev, pt⟩, fx⟩, rc⟩ M a
    obtain ⟨A, l, L, aux_sym_9982, -⟩ := ev.aux_sym_6360 M 0 (coprime_of_prime_lem hp a)
    exact aux_lem_6382 inj aux_sym_5084 aux_sym_9282 aux_sym_1707 ev r pt fx (rc _ (aux_lem_24486 ev.aux_sym_838 a)) (coprime_of_prime_lem hp a) l L (aux_sym_939 T m v.V p ev.G A L (aux_sym_9982 rfl a))
  rintro p v hp ⟨⟨rc, aux_sym_4369⟩, ⟨⟨ev, pt⟩, fx⟩, aux_sym_4428, aux_sym_2926⟩ M j k
  obtain ⟨A, l, L, -, le⟩ := ev.aux_sym_6360 M j k
  have aux_sym_5053 := ev.aux_sym_8675 M j A k l (aux_sym_4369 M j A k l)
  refine ⟨aux_sym_5053.1, aux_lem_6382 inj aux_sym_5084 aux_sym_9282 aux_sym_1707 ev r pt fx (rc _ j ((coprime_of_prime_lem hp ev.aux_sym_838).mul_left k)).1 k l L (aux_sym_4369 M j A k l),
    fun d k' α y y' hk sp => ?_⟩
  obtain ⟨η, rfl⟩ := (o.inj.2 α).2 ⟨d, hk⟩
  obtain ⟨z, rfl⟩ := o.im.1.ge sp.choose_spec.1.1
  obtain ⟨z', rfl⟩ := o.im.1.ge sp.choose_spec.2.1.1
  have aux_sym_5555 := k.mul_left (k'.pow_left 2)
  obtain ⟨A', l', -⟩ := ev.aux_sym_6360 _ j aux_sym_5555
  obtain ⟨t, t', cg⟩ := ((ev.aux_sym_8675 _ j A' aux_sym_5555 l' (aux_sym_4369 _ j A' aux_sym_5555 l')).2 z z').1 (mul_assoc 3 M _ ▸ sp)
  have iso := (aux_sym_4428 aux_sym_2926 d k' (.inr fun N => aux_sym_4369 N 0) η hk η (Subgroup.mem_zpowers η)).1
  rw [← o.eqv, ← o.eqv]
  refine (aux_sym_5053.2 _ _).2 ⟨t, t', T.aux_sym_1126 η t z ▸ T.aux_sym_1126 η t' z' ▸ ⟨(iso.2 _).2 cg.1, (iso.2 _).2 cg.2.1, fun f h => ?_⟩⟩
  simpa only [aux_eq_lem_303, inv_inv] using cg.2.2 (T.ρ η⁻¹ f) (m.aux_sym_7997.2 ⟨fun a q => by
    rw [← aux_eq_lem_12397, show a * η⁻¹ = η⁻¹ * (η * a * η⁻¹) by group, aux_eq_lem_12397,
      (m.aux_sym_7997.1 h).1 (η * a * η⁻¹) (le d η A' k' hk ((mul_assoc 3 M _).symm ▸ l') q)],
    (m.aux_sym_7997.1 ((iso.1 _).1 ((aux_eq_lem_28 η f).symm ▸ aux_lem_2089 bot_le h))).2⟩)
theorem aux_lem_23459 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_2 : aux_sym_2962.aux_sym_6966) (e2 : aux_sym_2962.complexEventuallyNhdsDef_17) (aux_sym_3795 : aux_sym_2902.auxDef_306) (aux_sym_9282 : auxDef_1029) (aux_sym_1707 : complexDef_511) (aux_sym_1168 : aux_sym_10087) (en : aux_sym_4729.M.aux_sym_6966 ℱ) (aux_sym_8675 : aux_sym_4729.M.complexDef_243 ℱ S) (aux_sym_3939 : aux_sym_4729.M.AuxNs3461 ℱ) (aux_sym_3081 : aux_sym_4729.M.AuxNs3633 ℱ S)
    (aux_sym_6360 : aux_sym_4729.M.coprimeDef_10 ℱ S) (mk : aux_sym_4729.M.coprimeDef_20 ℱ S) (rec : aux_sym_4729.M.auxDef_3463 ℱ S) (aux_sym_9957 : aux_sym_4729.M.auxDef_8135 ℱ S) : aux_sym_4729.M.auxDef_13535 (aux_sym_4729.aux_sym_8270 ℱ) S := by
  rintro D c 𝔱 _ T o m R aux_sym_490 z₀ rfl
  obtain ⟨M0, aux_sym_7414, is, -⟩ := z₀.aux_sym_6542
  have := aux_sym_10862.aux_sym_78 aux_sym_490.1.1
  have aux_sym_7269 := aux_sym_490.2.1
  obtain ⟨x₀, rfl, xs⟩ := (aux_sym_8675 D _ 3 T o m R z₀).1 c (aux_sym_1168 D c 𝔱 aux_sym_7269).1 aux_sym_490.2.2.1
  have r := xs.aux_sym_138
  obtain ⟨E, ev⟩ := aux_exists_lem_192 aux_sym_10862 aux_sym_2 e2 aux_sym_3795 en aux_sym_8675 aux_sym_6360 mk z₀
  refine aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 (rec D (S.C D) _ 𝔱 R rfl aux_sym_490).1.2 (aux_sym_9957 D _ 𝔱 3 T o m R aux_sym_490 z₀))
    (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_19645 ev) (aux_lem_8889 aux_sym_10862 aux_sym_3939 aux_sym_3081 z₀.up xs (aux_sym_1168 D _ 𝔱 aux_sym_7269).1 (aux_sym_4729.M.aux_lem_25768 aux_sym_490.2.2.1)).2)) ?_
  rintro p v hp ⟨⟨rc, aux_sym_4369⟩, ev, fx⟩ s δ Φ x I τ w y ty aux_sym_3843 aux_sym_7014 B W pt h
  have op := (T.up _ m.op.1).2.1 _ (aux_mem_lem_514 m.op.1 δ)
  obtain ⟨g, a, k⟩ := aux_mem_lem_2096 aux_sym_9282 ev.G W.1 op pt
  refine ⟨g, a, let ⟨η, b, on⟩ := k _ op; ⟨pt.smul a, fun f q l => by
    rw [← T.aux_sym_2867 η, (m.aux_sym_7997.1 q).1 η b, ← mul_smul]; exact on.2 f q l⟩, fun σ y' u F n M j c => ?_⟩
  obtain ⟨A, l, L, -⟩ := ev.aux_sym_6360 M j c
  obtain ⟨η, b, on⟩ := k _ ((T.up _ L.1).2.1 _ (aux_mem_lem_514 L.1 δ))
  have le : A ⊓ aux_sym_4629 δ A ≤ m.Γ ⊓ aux_sym_4629 δ m.Γ := inf_le_inf L.2.1 (Subgroup.comap_mono L.2.1)
  obtain ⟨p1, ε, e1, e2, aux_sym_7858⟩ := h _ (mul_mem b.1 a) (aux_lem_31098 le on)
  obtain ⟨γ, d, d'⟩ := (aux_iff_lem_387 is).1 (mul_mem b.1 a)
  obtain ⟨γ', f, f'⟩ := (aux_iff_lem_387 is (g := δ * η * δ⁻¹)).1 b.2
  have F' : aux_sym_3981 v.V p σ := fun a h _ => F a h
  obtain ⟨β, q, sp, aux_sym_4870⟩ := aux_lem_29073 (e := 1) aux_sym_1707 ev (by simpa using B) W (by simpa using F') ((fx σ F').2.2.2 x _ aux_sym_3843 aux_sym_7014) (aux_sym_3843 ▸ (fx σ F').2.1)
    (by simpa [aux_sym_3843] using (rc _ j ((coprime_of_prime_lem hp ev.aux_sym_838).mul_left c)).2 _ ty) c l L (aux_sym_4369 M j A c l) le_rfl d (aux_eq_lem_619 d' y) on p1
    ⟨ε, aux_lem_2089 le e1, e2, fun i => aux_lem_2089 le (aux_sym_7858 i)⟩ (fun f h => by simpa using F _ (aux_mem_lem_769 on.1.1 h)) n
  rw [show aux_sym_3395 β.1 * o.mat δ * aux_sym_3395 γ.1 = aux_sym_3395 (β * γ').1 * o.mat (δ * g) by
    rw [Units.val_mul, aux_eq_lem_7136, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group] at sp aux_sym_4870
  exact ⟨_, mul_mem q f, by rwa [← aux_eq_lem_2869, ← aux_lem_12298], (iff_of_prime_lem_12 ev.P ev.i hp (Nat.mul_pos three_pos (lt_of_prime_coprime_lem hp c)) (aux_sym_6375 n)).1 aux_sym_4870⟩
end aux_sym_6671.aux_sym_3000.Q
namespace aux_sym_6671.aux_sym_3000.Q
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs64
open aux_sym_6671.aux_sym_3000.P hiding aux_sym_326
open aux_sym_6671.aux_sym_2902.AuxStruct26 (aux_eq_lem_7136 aux_lem_3805)
open aux_sym_6671.aux_sym_2902 (aux_sym_9930 aux_sym_3395 eq_of_ring_hom_lem_405 aux_sym_6933 aux_lem_4726 aux_lem_30736 aux_sym_6724 aux_sym_9260 auxDef_13783 aux_lem_419 aux_sym_10111)
open aux_sym_6671.AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 AuxNs104 aux_sym_6058 aux_decl_38 aux_sym_79 aux_sym_326 auxDef_501 auxDef_8790 aux_sym_5458)
variable {D : AuxStruct54} {p d M N j e : ℕ} {v : aux_sym_360 p} {V : ValuationSubring ℂ} {C : D.AuxNs171} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {g g' : T.G}
  {γ γ' : aux_sym_5527 D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ} {E : aux_sym_5046 D.n ℂ} {c y y' : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n}
theorem aux_lem_6143 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_2 : aux_sym_2962.aux_sym_6966) (e2 : aux_sym_2962.complexEventuallyNhdsDef_17) (aux_sym_3795 : aux_sym_2902.auxDef_306) (inj : auxDef_3965) (aux_sym_5084 : auxDef_5237) (aux_sym_1168 : aux_sym_10087) (t1 : primeComplexDef_19) (en : aux_sym_4729.M.aux_sym_6966 ℱ) (aux_sym_9439 : aux_sym_4729.M.AuxNs3205 ℱ S)
    (tor : aux_sym_4729.M.auxDef_11570 ℱ) (aux_sym_9932 : aux_sym_4729.M.primeDef_43 ℱ S) (aux_sym_8675 : aux_sym_4729.M.complexDef_243 ℱ S) (aux_sym_3939 : aux_sym_4729.M.AuxNs3461 ℱ) (aux_sym_3081 : aux_sym_4729.M.AuxNs3633 ℱ S) (rec : aux_sym_4729.M.auxDef_3463 ℱ S) (h_step_39325 : aux_sym_4729.M.auxDef_3736 ℱ S) (aux_sym_3463 : aux_sym_4729.M.auxDef_191 ℱ S)
    (h_step_43293 : aux_sym_4729.M.coprimeDef_6 ℱ S) (h_step_7974 : aux_sym_4729.M.auxDef_13535 ℱ S) : aux_sym_4729.M.auxDef_10154 (aux_sym_4729.aux_sym_8270 ℱ) S := by
  intro D c 𝔱 R aux_sym_490 m₀ m0' aux_sym_2765
  have := aux_sym_10862.aux_sym_78 aux_sym_490.1.1
  have aux_sym_7269 := aux_sym_490.2.1
  obtain ⟨T, o, m, z₀⟩ := aux_sym_9439.aux_sym_8248 rfl aux_sym_490.1 aux_sym_4729.M.aux_sym_862
  have is := z₀.is
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_sym_8675 D _ 3 T o m _ z₀
  obtain ⟨x, rfl, xs⟩ := aux_sym_8407 c (aux_sym_1168 D c 𝔱 aux_sym_7269).1 (aux_sym_4729.M.aux_lem_25768 aux_sym_490.2.2.1)
  have r := xs.aux_sym_138
  obtain ⟨E, P, aux_sym_2167⟩ := aux_lem_24215 aux_sym_2 e2 aux_sym_3795 en aux_sym_490.1
  obtain ⟨f1, f2⟩ := aux_lem_8889 aux_sym_10862 aux_sym_3939 aux_sym_3081 z₀.up xs (aux_sym_1168 D _ 𝔱 aux_sym_7269).1 (aux_sym_4729.M.aux_lem_25768 aux_sym_490.2.2.1)
  have rc := rec D (S.C D) _ 𝔱 R rfl aux_sym_490
  refine ⟨aux_sym_4729.M.aux_lem_9495 (h_step_43293 D _ 𝔱 R aux_sym_490).1, aux_sym_4729.M.of_prime_lem_48 (aux_sym_4729.M.aux_lem_18178 (aux_sym_3463 D _ 𝔱 R aux_sym_490 m₀ m0' aux_sym_2765) (h_step_39325 D _ 𝔱 3 T o m _ aux_sym_490.up z₀)) fun l _ lp _ ⟨d1, d2⟩ => ?_⟩
  have := aux_sym_10862.aux_sym_78 (show 65536 ≤ l by omega)
  refine aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 d1 (tor D _ 𝔱 (3 * m₀) (ℱ R) aux_sym_490.up
      (by positivity) (aux_sym_10862.mul _))) (aux_sym_4729.M.aux_lem_18178 (h_step_43293 D _ 𝔱 R aux_sym_490).2 (h_step_7974 D _ 𝔱 3 T o m _ aux_sym_490.up z₀ rfl)))
      (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 rc.1.2 rc.2) (aux_sym_4729.M.aux_lem_18178 f2 (aux_sym_9932 D _ 3 T o m (ℱ l) z₀.up _ 𝔱 l aux_sym_490.up rc.up lp (by omega) d2))))
      (aux_sym_4729.M.aux_lem_19645 (aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_lem_22987 aux_sym_6691 aux_sym_2167) (aux_sym_4729.M.coprime_lem_3 three_pos)) (aux_sym_4729.M.aux_lem_22987 f1 (aux_sym_4729.M.aux_lem_24926 xs.aux_sym_283))))) ?_
  rintro p v hp ⟨⟨⟨⟨aux_sym_9054, tr⟩, aux_sym_8248, fr⟩, ⟨rc, aux_sym_1403⟩, f2, aux_sym_10091⟩, ⟨⟨⟨G, aux_sym_6690, -, aux_sym_5404, -⟩, i⟩, aux_sym_838⟩, f1, pt⟩
  obtain ⟨δ', ty⟩ := tr _ (t1 D _ 𝔱 aux_sym_7269).1
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 ⟨_, ty.1.choose_spec⟩
  have ty' : aux_sym_6522 v (o.pr x) 𝔱 (o.mat δ) := aux_lem_24265 (Dvd.intro _ rfl) ty
  obtain ⟨I, τ₀, c₀⟩ := (inj T m v.V p G _).1 pt
  have aux_sym_7014 := (aux_eq_lem_11511 G c₀).2
  have z0 : T.ev x (m.z (I 0)) ≠ 0 := fun z => by simp [z] at aux_sym_7014
  have q : ∀ l, T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z l) = (T.ev x (m.z (I 0)))⁻¹ * T.ev x (m.z l) := fun l => (m.aux_sym_7014 l _ x).trans (by simp)
  obtain ⟨τ, c⟩ := exists_of_complex_lem_40 c₀ (t := (Units.mk0 _ z0)⁻¹) (by simp [aux_sym_7014])
  obtain ⟨s, Φ, B, h⟩ := aux_sym_10091 δ _ I τ ty' (eq_of_complex_lem_887 _ x) (fun l => q l ▸ mul_mem (inv_mem (r _)) (r l)) c
  obtain ⟨w, W⟩ := aux_sym_5084 T m v.V p G _ I τ c
  obtain ⟨j, f, aux_sym_5055, fd, aux_sym_1305, h⟩ := h w W
  obtain ⟨k, H, H1, H2⟩ := (aux_sym_5404 rfl).2 j f aux_sym_5055 fd
  have aux_sym_4494 : ∀ {σ}, v.AuxNs3849 σ → aux_sym_3981 v.V 1 σ := fun F a h _ => by rw [pow_one]; exact F a h
  refine ⟨_, ⟨ty, fun h a b => tr h ⟨a, b⟩, fun σ F => (F.elim (fun F => f2 σ fun a h _ => F a h) fun F => f1 σ (aux_sym_4494 F)).imp_right And.left,
    aux_sym_9054.1, aux_sym_8248, ⟨fun σ y' u F n M j a => ?_, k, H, H1, eq_of_complex_lem_887 _ x ▸ (H2 _ c.1).2 aux_sym_1305, fun y un => ?_⟩, fun σ u π F => aux_sym_1403 σ u π (aux_sym_4494 F)⟩,
    aux_sym_9054.2, (aux_sym_5404 rfl).1⟩
  · obtain ⟨u₀, n₀⟩ := (f2 σ fun a h _ => F a h).2.1
    obtain ⟨β, b, rfl, e⟩ := aux_lt_lem_509 n₀ n
    have M0 := Nat.mul_pos three_pos (lt_of_prime_coprime_lem hp a)
    obtain ⟨g, g1, g2⟩ := aux_eq_lem_1537 is b
    refine ⟨β, b, ?_, (iff_of_prime_lem_12 P i hp M0 (aux_sym_6375 n)).1 (aux_lem_31853 P i (aux_lem_11856 P i β.1 ((rc _ j (aux_sym_838.mul_left a)).2 _ ty' σ u₀ (fun a h _ => F a h) n₀))
      (aux_eq_lem_7136 β.1 _ ▸ aux_lem_16427 P i (aux_lem_4726 (e _ (Nat.mul_pos M0 (pow_pos hp.pos j))))))⟩
    rw [← eq_of_complex_lem_887 (Units.mk0 _ z0)⁻¹ x, ← o.eqv, ← eq_of_complex_lem_887 s, B.pb.2, ← aux_eq_lem_619 g2]
    exact aux_lem_12438 ((aux_sym_6690 _).2 ⟨1, by rw [one_smul]; exact c.1.smul g1⟩)
  · obtain ⟨z, rfl⟩ := o.im.1.ge un.choose_spec.1.1
    obtain ⟨t, a⟩ := (aux_sym_6690 z).1 ⟨_, un.choose_spec.1⟩
    rw [← eq_of_complex_lem_887 t z] at un ⊢
    obtain ⟨g, g1, -, g2⟩ := fr s δ Φ _ I τ w _ ty' (eq_of_complex_lem_887 _ x) (by rw [q, inv_mul_cancel₀ z0]) B W a fun g b =>
      h _ (by rw [← m.aux_mem_lem_2490 aux_sym_5055 g b, T.aux_sym_2867]; exact (H2 _ a).1 un)
    obtain ⟨γ, b, b'⟩ := (aux_iff_lem_387 is).1 g1
    exact ⟨γ, b, by rwa [map_mul, b'] at g2⟩
end aux_sym_6671.aux_sym_3000.Q
namespace aux_sym_6671.aux_sym_3000.aux_sym_5412
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000.Q MvPowerSeries
open aux_sym_6671.aux_sym_3000.P hiding aux_sym_326
open aux_sym_6671.aux_sym_2902 (aux_sym_3395 aux_sym_6933 aux_lem_4726 auxDef_13783)
open aux_sym_6671.AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_decl_38 aux_sym_79)
variable {D : AuxStruct54} {p d : ℕ} {V : ValuationSubring ℂ} {C : D.AuxNs171} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {g : T.G} {s : ℂˣ} {x : T.X}
  {Φ : aux_sym_5908 T} {I : aux_sym_6119 m} {τ : aux_sym_2678 T} {σ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ}
theorem complex_sum_eq_lem_38 {ℱ : ℕ → ℕ} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) {n R} {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (aux_sym_3583 n ℂ)) (a : ∀ i j, aux_sym_4729.aux_sym_1701 R (e i j))
    (l : n ≤ R) (B : aux_sym_4729.aux_sym_6058 R) : ∃ N : ι → Fin n → ℂ, (∀ i b, aux_sym_4729.aux_sym_1701 (ℱ R) (N i b)) ∧ ∀ (Δ : aux_sym_5046 n ℂ) a b, Δ a b = ∑ i, (Δ *ᵥ e i) a * N i b := by
  obtain ⟨N, -, h⟩ := complex_sum_eq_lem_75 e fun i j => aux_sym_4729.M.aux_lem_1861 (a i j)
  let ε := e.indexEquiv (Pi.basisFun ℂ (Fin n))
  refine ⟨N, fun i b => ε.symm_apply_apply i ▸ aux_sym_10862.aux_lem_18589 (E := of fun s t => e (ε.symm t) s) (E' := of fun t s => N (ε.symm t) s)
    (fun _ _ => a _ _) (mul_eq_one_comm.1 (Matrix.ext fun s t => ?_)) ((Fintype.card_fin n).trans_le l) B (ε i) b, h⟩
  rw [h 1 s t, Matrix.mul_apply, ← ε.symm.sum_comp]
  simp
theorem aux_lem_11451 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (m0 : aux_sym_2902.aux_sym_67) (fn : auxDef_5492) (t1 : auxDef_10135) (aux_sym_969 : aux_sym_7922.auxDef_11297) (aux_sym_5325 : auxDef_9884) (inj : auxDef_3965) (tan : auxDef_10400) (aux_sym_7513 : idealRingHomDef_3)
    (aux_sym_7530 : complexListProdDef_2) (aux_sym_5026 : aux_sym_4497) (aux_sym_7358 : auxDef_12607) (aux_sym_8899 : primeComplexDef_12) (aux_sym_2067 : auxDef_7541) (aux_sym_3708 : auxDef_8215) (aux_sym_1168 : aux_sym_10087) (aux_sym_8463 : primeComplexDef_19) (aux_sym_9439 : aux_sym_4729.M.AuxNs3205 ℱ S) (aux_sym_676 : aux_sym_4729.M.auxDef_1136 ℱ)
    (aux_sym_10046 : aux_sym_4729.M.aux_sym_8862 ℱ S) (tor : aux_sym_4729.M.auxDef_11570 ℱ) (aux_sym_3939 : aux_sym_4729.M.AuxNs3461 ℱ) (aux_sym_3081 : aux_sym_4729.M.AuxNs3633 ℱ S) (aux_sym_6360 : aux_sym_4729.M.coprimeDef_10 ℱ S) (aux_sym_10685 : aux_sym_4729.M.coprimeDef_5 ℱ) (rc : aux_sym_4729.M.auxDef_8432 ℱ S) : aux_sym_4729.M.auxDef_14125 (aux_sym_4729.aux_sym_8270 ℱ) S := by
  intro D C 𝔱 R one e₀ aux_sym_490
  have := aux_sym_10862.aux_sym_78 aux_sym_490.1.1
  obtain ⟨ρ, aux_sym_4713⟩ := aux_sym_676 D 𝔱 R one aux_sym_490
  obtain ⟨T, o, m, z₀⟩ := aux_sym_9439.aux_sym_8248 e₀ aux_sym_490.1 aux_sym_4729.M.aux_sym_862
  have is := z₀.is
  obtain ⟨x, aux_sym_3843, xs, h1, h2⟩ := coprime_complex_eq_lem aux_sym_10862 inj aux_sym_7530 aux_sym_5026 aux_sym_8463 aux_sym_10046 tor aux_sym_6360 aux_sym_4713 z₀
  have r := xs.aux_sym_138
  have ae : ∀ i b, aux_sym_4729.aux_sym_1701 (ℱ R) (ρ.e i b) := fun i b => aux_sym_4713.2.2.1 i (b, ())
  obtain ⟨N, aux_sym_5446, hN⟩ := complex_sum_eq_lem_38 aux_sym_10862 ρ.e ae z₀.sd.2.1.1 z₀.sd.1
  refine aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 h2 (aux_sym_4729.M.aux_lem_18178 (rc D C 𝔱 R one e₀ aux_sym_490).2 (aux_sym_10685 D 𝔱 R one aux_sym_490))) (aux_sym_4729.M.aux_lem_19645 (aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_lem_22987 h1 (aux_sym_4729.M.aux_lem_22987 aux_sym_4729.M.aux_ne_lem_28
    (aux_lem_8889 aux_sym_10862 aux_sym_3939 aux_sym_3081 z₀.up xs (aux_sym_3843 ▸ (aux_sym_1168 D _ 𝔱 one.1).1) (aux_sym_3843 ▸ aux_sym_4729.M.aux_lem_25768 aux_sym_490.2.2.1)).1)) (aux_sym_4729.M.aux_lem_22987 (aux_sym_6360 D C 3 T o m _ z₀).2.1
      (aux_sym_4729.M.aux_lem_13018 fun i => aux_sym_4729.M.aux_lem_13018 fun b => aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_mem_lem_838 (ae i b)) (aux_sym_4729.M.aux_mem_lem_838 (aux_sym_5446 i b))))))) ?_
  rintro p v hp ⟨⟨⟨δ, ty, aux_sym_1028, aux_sym_4369⟩, rc, aux_sym_10685⟩, ⟨⟨G, cp, pt⟩, aux_sym_838, fx⟩, aux_sym_6360, aux_sym_6371⟩ σ u π F n hπ a b
  obtain ⟨I, τ, c⟩ := (inj T m v.V p G x).1 pt
  have z0 := v.V.valuation.ne_zero_iff.1 ((aux_eq_lem_11511 G c).2 ▸ one_ne_zero)
  obtain ⟨τ, c⟩ := exists_of_complex_lem_40 c (t := (Units.mk0 _ z0)⁻¹) (by simp [(aux_eq_lem_11511 G c).2])
  obtain ⟨s, Φ, B⟩ := aux_sym_1028 _ I τ c fun i => (aux_sym_4673 _ x i).symm.subst (motive := (· ∈ aux_sym_4014)) (mul_mem (inv_mem (r _)) (r i))
  have z : T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z (I 0)) = 1 := (aux_sym_4673 _ x _).trans (inv_mul_cancel₀ z0)
  have fx' := fun σ F => (fx σ F).2.2.2 _ _ (eq_of_complex_lem_887 _ x) z
  have h_step_14252 := (eq_of_complex_lem_887 (Units.mk0 _ z0)⁻¹ x).trans aux_sym_3843
  generalize (Units.mk0 _ z0)⁻¹ • x = y at *
  have u1 : ∀ σ u, aux_sym_3981 v.V 1 σ → C.AuxNs1714 σ D.y₀ D.y₀ u → ∀ M : ℕ, M.Coprime p → aux_sym_2711 M (u M) 1 := fun σ u F n M k =>
    aux_lem_4726 (of_coprime_lem_14 k (by simpa only [aux_sym_1308, pow_zero, mul_one] using ((rc M 0 k).1 σ u F n).1))
  obtain ⟨w, tg, aux_sym_5630⟩ := tan D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is y h_step_14252
  obtain ⟨P, aux_sym_2935, eg⟩ := aux_sym_7358 T m v.V p G y I τ w c z tg
  obtain ⟨s₁, l, e₁, -, f₁, d₁, cm⟩ := aux_sym_5630 δ ty.2.1
  obtain rfl : s = s₁ := mul_inv_eq_one.1 (aux_sym_1362 (m := m) (x := y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 f₁.symm, B.pb.2])
  obtain ⟨i, hδ⟩ := ty.1
  obtain ⟨u', wf, -⟩ := (m0 D (auxDef_13783 C) σ _ _ u n).1
  obtain ⟨d, θ, W, k, hθ, aux_sym_8806, q⟩ := aux_sym_10685 u u' (2 * i + 1) wf (aux_mem_lem_2777 t1 one.1 n)
  obtain ⟨θ, rfl⟩ := (o.inj.2 θ).2 ⟨d, hθ⟩
  obtain ⟨s', l', e₂, -, f₂, d₂, -⟩ := aux_sym_5630 θ aux_sym_8806
  have al := (aux_eq_lem_10027 G c B.aux_sym_2728.2 z f₂).2
  obtain ⟨Θ, pb⟩ := (aux_sym_5325 T).2.2 s' θ al
  obtain ⟨A₁, -, L₁, -, j₁⟩ := aux_sym_6360 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, L, -⟩ := aux_sym_6360 _ 0 (k.pow_left 2)
  have E := aux_sym_4369 _ 0 A (k.pow_left 2) iA L
  have le := fun η h => (j₁ d η A k h iA).trans (Subgroup.comap_mono L₁.2.1)
  have iso := aux_sym_969 T m m v.V p θ A A o.can.1 G G L.2.1 L.2.1 E E (le θ hθ) (fun a r => by simpa using le θ⁻¹ (aux_lem_14792 hθ) r)
    fun x => iff_of_true (aux_sym_1588 cp _) (aux_sym_1588 cp _)
  have aux_sym_6690 := (aux_sym_7513 T m v.V p G A L.1 L.2.1 E).1 y I τ c
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have aux_sym_5355 := aux_sym_2067 T m v.V p G s δ Φ y I τ A π s' θ Θ σ B (aux_decl_78 fn aux_sym_8899 aux_sym_3708 is G B z fun σ F => ⟨fx' σ F,
      (fx σ F).2.1.imp fun u n => by rw [aux_sym_3843] at n; exact ⟨h_step_14252.symm ▸ n, u1 σ u F n⟩⟩) z (by
      have := congrArg det (eg s δ Φ _ B.pb.1 B.pb.2 (d₁ Φ B.pb.1))
      rw [det_mul, det_mul, mul_comm, mul_right_inj' aux_sym_2935, det_diagonal] at this
      rw [det_smul, this, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [map_mul, ty.2.2.2 _ 1 _ (ρ.e.ne_zero _) (by simpa using aux_sym_1808 ρ (ρ.J _, 0)) (e₁ _), zpow_one, ← map_mul, inv_mul_cancel₀ p0, map_one])
    L.1 (le_inf L.2.1 (le θ hθ)) aux_sym_6690 hπ pb f₂ (fun j => aux_sym_6690 _ (by
      obtain ⟨j', t⟩ := aux_eq_lem_12475 ((iso.2 y).2 c.1)
      have := (v.V.valuation_le_one_iff _).2 (c.1.1 j')
      rw [← f₂, aux_sym_4673, map_mul, t, mul_one, v.V.valuation_le_one_iff] at this
      refine m.aux_sym_7997.2 ⟨aux_mem_lem_466 (le θ hθ) (aux_sym_10978 pb (m.aux_sym_961 j)), (m.aux_sym_7997 (A := ⊥)).1 ?_ |>.2⟩
      rw [alg_hom_eq_lem_44 pb al]
      exact mul_mem (m.aux_le_lem_1756 bot_le (m.aux_sym_3826 this)) ((iso.1 _).1 (by rw [aux_eq_lem_28]; exact m.aux_le_lem_1756 bot_le (m.aux_mem_lem_1810 _ j)))))
    F (fx' σ F).1 fun a r => aux_sym_187 fn m0 is hp v aux_sym_838 (fx' σ F) (h_step_14252.symm ▸ n) (u1 σ u F n) hδ hθ k (cm θ aux_sym_8806) f₂ q ⟨L.2.1 r, le θ hθ r⟩
  have aux_sym_10448 : ∀ {X : aux_sym_5046 D.n ℂ}, aux_sym_9049 v 1 X → ∀ a b, v.V.valuation (X a b) < 1 := by
    rintro _ ⟨X, t, rfl⟩ a b
    exact (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le (by rw [pow_one]; exact v.lt) ((v.V.valuation_le_one_iff _).2 (iff_of_complex_lem_75.1 t a b)))
  rw [hN (_ - _) a b, ← inv_div (σ π)]
  refine v.V.valuation.map_sum_lt one_ne_zero fun j _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le
    (fin ρ (g := aux_decl_38 (o.mat θ)) (g' := aux_decl_38 (o.mat θ⁻¹)) (fun i a => (aux_sym_6371 i a).1) (aux_sym_10448 ?_) (aux_lem_29620 (Rat.castHom ℂ) hθ.2.1.1) (by rw [← aux_eq_lem_12289, aux_eq_lem_10373, aux_eq_lem_8533])
      (fun _ => aux_eq_lem_2458 aux_sym_8806 (ρ.tor _)) e₂ (fun j => lt_of_det_complex_lem_2 aux_sym_2935 (eg s' θ Θ _ pb f₂ (d₂ Θ pb)) aux_sym_5355 (j.cast o.can.2.symm)) ?_ (fun x t k a => ?_) j a)
    ((v.V.valuation_le_one_iff _).2 (aux_sym_6371 j b).2))
  · have t : o.mat θ - aux_sym_3395 (u (p ^ (2 * i + 1))) = (p : ℚ) • (((p ^ (2 * i) : ℕ) : ℚ) / d) • aux_sym_3395 W := by
      rw [(eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 hθ.1.ne')).2 q, smul_smul, smul_smul]; congr 1; push_cast; ring
    refine ((aux_sym_5671 (show aux_sym_2711 (p ^ 1) (u p) (u (p ^ (2 * i + 1))) by
      rw [pow_one]; exact aux_sym_6375 n p _ (pow_pos hp.pos _) (dvd_pow_self p (2 * i).succ_ne_zero))).add
      (aux_sym_9049.aux_sym_191 ⟨_, aux_sym_6886 (aux_sym_9911 hp k _) (aux_sym_874 W), ((congrArg aux_decl_38 t).trans (aux_eq_lem_5473 _ _)).trans (by rw [pow_one]; rfl)⟩)).aux_decl_157 ?_
    rw [aux_eq_lem_10887]; abel
  · refine (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp.one_lt)).1 ?_
    rw [← map_pow, div_pow, ← map_pow, hπ, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), map_one]
  · obtain ⟨w, r, e⟩ := ((rc 1 1 (Nat.coprime_one_left p)).1 σ u F n).2 x t k a
    rw [aux_eq_lem_10887, aux_eq_lem_8533, one_mul, pow_one, pow_one] at e
    exact (congrArg _ e).trans_lt ((map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 r)))
end aux_sym_6671.aux_sym_3000.aux_sym_5412
