import Proofs.Matrix.MatrixDetSubmoduleExists
import Proofs.Polynomial.PolyMatrixSubmoduleIff3
import Proofs.IntermediateField.IntermediateFieldMatrixDet18

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_9823
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs64.P aux_sym_6671.aux_sym_3000 aux_sym_6671.aux_sym_3000.Q
open aux_sym_6671.aux_sym_2902.AuxStruct26 (aux_eq_lem_7136)
open aux_sym_6671.aux_sym_2902 (aux_sym_3395 aux_sym_6933 aux_lem_4726 aux_lem_30736 aux_sym_6724 aux_sym_9260 auxDef_13783)
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_6058 aux_sym_79)
open aux_sym_6570 (aux_decl_241 aux_sym_8003)
variable {D : AuxStruct54} {p M : ℕ} {γ : aux_sym_5527 D.n} {δ β : aux_sym_5046 D.n ℚ}
theorem aux_lem_11015 {ℱ : ℕ → ℕ} (S : aux_sym_10109) (cn : aux_sym_4729.M.finsetCardDef_5 ℱ) : aux_sym_4729.M.auxDef_14079 ℱ S := by
  classical
  intro D C M T o m R z₀ c 𝔱 aux_sym_490
  have is := z₀.is
  refine aux_sym_4729.M.of_prime_lem_42 (cn D c 𝔱 M R aux_sym_490 z₀.aux_sym_326) fun p v _ h δ ty => ?_
  obtain ⟨a, S, n, k⟩ := h _ ty
  refine ⟨a, fun β b g l => ?_, S.preimage o.mat o.inj.1.injOn, (Finset.card_le_card_of_injOn o.mat
    (fun _ h => Finset.mem_preimage.1 h) o.inj.1.injOn).trans_lt (o.can.2 ▸ n), fun β b => ?_⟩
  · obtain ⟨γ, q, e⟩ := (aux_iff_lem_387 is).1 l
    simp only [Set.mem_preimage, map_mul, e]; exact aux_mem_lem_280 b q
  obtain ⟨t, t1, t2, γ, q, e⟩ := k _ b
  obtain ⟨t, rfl⟩ := (o.inj.2 t).2 ⟨p, t2.1⟩
  exact ⟨t, Finset.mem_preimage.2 t1, (aux_iff_lem_387 is).2 ⟨γ, q, by rw [map_mul, e, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩⟩
theorem aux_lem_1885 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_2 : aux_sym_2962.aux_sym_6966) (e2 : aux_sym_2962.complexEventuallyNhdsDef_17) (aux_sym_3795 : aux_sym_2902.auxDef_306) (aux_sym_1168 : aux_sym_10087) (en : aux_sym_4729.M.aux_sym_6966 ℱ) (aux_sym_8675 : aux_sym_4729.M.complexDef_243 ℱ S) (aux_sym_3939 : aux_sym_4729.M.AuxNs3461 ℱ) (aux_sym_3081 : aux_sym_4729.M.AuxNs3633 ℱ S)
    (aux_sym_6360 : aux_sym_4729.M.coprimeDef_10 ℱ S) (mk : aux_sym_4729.M.coprimeDef_20 ℱ S) (rec : aux_sym_4729.M.auxDef_3463 ℱ S) (aux_sym_9957 : aux_sym_4729.M.auxDef_8135 ℱ S) : aux_sym_4729.M.auxDef_8688 (aux_sym_4729.aux_sym_8270 ℱ) S := by
  rintro D c 𝔱 _ T o m R aux_sym_490 z₀ rfl
  obtain ⟨M0, aux_sym_7414, is, -⟩ := z₀.aux_sym_6542
  have := aux_sym_10862.aux_sym_78 aux_sym_490.1.1
  have aux_sym_7269 := aux_sym_490.2.1
  obtain ⟨x₀, rfl, xs⟩ := (aux_sym_8675 D _ 3 T o m R z₀).1 c (aux_sym_1168 D c 𝔱 aux_sym_7269).1 aux_sym_490.2.2.1
  have r := xs.aux_sym_138
  obtain ⟨E, ev⟩ := aux_exists_lem_192 aux_sym_10862 aux_sym_2 e2 aux_sym_3795 en aux_sym_8675 aux_sym_6360 mk z₀
  refine aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 (rec D (S.C D) _ 𝔱 R rfl aux_sym_490).1.2 (aux_sym_9957 D _ 𝔱 3 T o m R aux_sym_490 z₀))
    (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_19645 ev) (aux_lem_8889 aux_sym_10862 aux_sym_3939 aux_sym_3081 z₀.up xs (aux_sym_1168 D _ 𝔱 aux_sym_7269).1 (aux_sym_4729.M.aux_lem_25768 aux_sym_490.2.2.1)).2)) ?_
  rintro p v hp ⟨⟨rc, aux_sym_4369⟩, ev, fx⟩ δ x y i ty aux_sym_3843 aux_sym_7014 pt h σ y' u F n N j k
  obtain ⟨A, l, L, -⟩ := ev.aux_sym_6360 N j k
  have F' : aux_sym_3981 v.V p σ := fun a h _ => F a h
  have f := (fx σ F').2.2.2 x _ aux_sym_3843 aux_sym_7014
  obtain ⟨u₀, n₀⟩ := (fx σ F').2.1
  replace rc := (rc _ j ((coprime_of_prime_lem hp ev.aux_sym_838).mul_left k)).2 _ ty σ u₀ F' n₀
  rw [← aux_sym_3843] at n₀
  obtain ⟨Ψ, a⟩ := f.2 _ _ u₀ n₀
  obtain ⟨g, b, h⟩ := h σ Ψ A F' (of_prime_coprime_lem_3 ev.P ev.i hp ev.mk' f n₀ k l L.2.1 a) L (aux_sym_4369 N j A k l)
  obtain ⟨γ, d, d'⟩ := (aux_iff_lem_387 is).1 b.1
  obtain ⟨γ', f, f'⟩ := (aux_iff_lem_387 is (g := δ * g * δ⁻¹)).1 b.2
  have z0 := Nat.mul_pos (Nat.mul_pos three_pos (lt_of_prime_coprime_lem hp k)) (pow_pos hp.pos j)
  have aux_sym_7014 := Nat.mul_pos three_pos z0
  obtain ⟨y₂, aux_sym_2424, n₂, c⟩ := (auxDef_13783 (S.C D)).tot _ σ _ _ u₀ aux_sym_7014 (Dvd.intro _ rfl) n₀ _ (aux_sym_3720 (g • y))
  obtain ⟨β, q, rfl, c'⟩ := aux_lt_lem_509 n₂ (aux_eq_lem_619 d' y ▸ aux_lem_28250 n d)
  obtain ⟨x₂, rfl⟩ := o.im.1.ge ((S.C D).wf _ _ _ _ n₂).2.1
  obtain ⟨s', mv⟩ := a.2.2 _ A z0 (aux_eq_lem_15743 ev.P ev.i l) _ x₂ aux_sym_2424 n₂ c
  obtain ⟨t, cg⟩ := h _ mv fun f h => F _ (aux_sym_6412.aux_mem_lem_769 (pt.smul b.1).1 h)
  obtain ⟨b', r, r'⟩ := aux_eq_lem_1537 is q
  have e : aux_sym_3395 β.1 * o.mat δ * aux_sym_3395 γ.1 = aux_sym_3395 (β * γ').1 * o.mat δ := by
    rw [Units.val_mul, aux_eq_lem_7136, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group
  have sp := ((ev.aux_sym_8675 N j A k l (aux_sym_4369 N j A k l)).2 (b' • δ • g • y) (b' • x₂)).2 ⟨t, s', by simpa only [T.aux_sym_1126] using aux_lem_1635 L r cg⟩
  rw [aux_eq_lem_619 r' x₂, o.eqv, o.eqv, o.eqv, r', d', ← aux_lem_12298, ← aux_lem_12298, e] at sp
  have aux_sym_4870 := aux_lem_33238 ev.P ev.i γ d (aux_lem_31853 ev.P ev.i (aux_lem_11856 ev.P ev.i β.1 rc) (aux_eq_lem_7136 β.1 _ ▸ aux_lem_16427 ev.P ev.i (aux_lem_4726
    (aux_lem_30736 (c' _ z0) (aux_sym_6724 aux_sym_6933 (aux_lem_30736 (aux_sym_6375 n₂ _ _ aux_sym_7014 (Dvd.intro_left _ rfl)) (aux_lem_30736 (aux_sym_9260 (Dvd.intro_left _ rfl) c)
      (aux_lem_4726 (aux_sym_6375 n₀ _ _ aux_sym_7014 (Dvd.intro_left _ rfl))))))))))
  rw [← aux_eq_lem_7136, Units.inv_mul_cancel_right, e] at aux_sym_4870
  exact ⟨_, mul_mem q f, by rwa [← aux_eq_lem_2869, ← aux_lem_12298], (iff_of_prime_lem_12 ev.P ev.i hp (Nat.mul_pos three_pos (lt_of_prime_coprime_lem hp k)) (aux_sym_6375 n)).1 aux_sym_4870⟩
theorem aux_lem_3863 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_8744 : auxDef_9884) (n1 : aux_sym_10678) (al : aux_sym_4729.M.auxDef_8567 ℱ S) (hb : aux_sym_4729.M.auxDef_14079 ℱ S) (aux_sym_6407 : aux_sym_4729.M.auxDef_13518 ℱ S) (aux_sym_8675 : aux_sym_4729.M.complexDef_243 ℱ S) (aux_sym_6360 : aux_sym_4729.M.coprimeDef_10 ℱ S)
    (aux_sym_4428 : aux_sym_4729.M.coprimeDef_26 ℱ S) : aux_sym_4729.M.primeDef_43 (aux_sym_4729.aux_sym_8270 ℱ) S := by
  intro D C M T o m R z₀ c 𝔱 r aux_sym_490 rec aux_sym_5381 _ den
  have := aux_sym_10862.aux_sym_78 aux_sym_490.1.1
  have := aux_sym_490.1.2.1.1
  have aux_sym_7269 := aux_sym_490.2.1
  obtain ⟨Δ, -, aux_sym_3682, -⟩ := (aux_sym_6360 D C M T o m R z₀).1 r M ⊤
  refine aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 den (aux_sym_4729.M.aux_lem_18178 (hb D C M T o m R z₀ c 𝔱 aux_sym_490) (aux_sym_6407 D C M T o m R z₀ c 𝔱 aux_sym_490 rec))) (aux_sym_4729.M.aux_lem_19645 (aux_sym_4729.M.aux_lem_22987
    (aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_lem_22582 al z₀.eq aux_sym_490.1) (aux_sym_4428 D C M T o m R z₀)) (aux_sym_4729.M.aux_lem_22987 (aux_sym_8675 D C M T o m R z₀).2 (aux_sym_4729.M.aux_lem_24926 (aux_sym_4729.M.aux_mem_lem_972 aux_sym_10862 R D.n aux_sym_5381.pos)))))) ?_
  rintro p v hp ⟨⟨den, hb, aux_sym_6407⟩, ⟨aux_sym_2926, aux_sym_4428⟩, aux_sym_8675, al⟩ δ x I τ ty aux_sym_3843 aux_sym_638 aux_sym_1771
  obtain ⟨s, e⟩ := (o.im.2 (δ • x) x).1 (by rw [o.eqv, aux_sym_3843, aux_eq_lem_6230 aux_sym_7269.1.2.2 ty.2.1])
  obtain ⟨i, n⟩ := m.aux_sym_1398 (δ • x)
  obtain ⟨Φ, b⟩ := (aux_sym_8744 T).2.2 s δ (by
    rw [eq_div_of_mul_eq n (aux_sym_6412.aux_sym_4673 s _ i).symm, ← e]
    exact div_mem (aux_sym_638 i) (mem_algebraicClosure_iff.2 (by simpa only [aux_eq_lem_303, inv_inv] using aux_sym_6412.aux_lem_29301 aux_sym_638 (T.ρ δ⁻¹ (m.z i)))))
  refine ⟨s, Φ, n1 T m v.V p aux_sym_8675.1 _ δ s Φ x I τ Δ (hb δ ty).2 (hb δ ty).1 b e.symm aux_sym_1771 aux_sym_638 (den Δ x aux_sym_3682 aux_sym_3843 aux_sym_1771.1) fun η l => ?_⟩
  obtain ⟨j, h⟩ := ((aux_sym_3682 η).1 l).1
  have q := coprime_of_prime_lem hp (aux_lem_21119 al j)
  have k := aux_sym_4428 aux_sym_2926 _ q (.inl (aux_lem_21119 al j))
  obtain ⟨η', h', a⟩ := aux_sym_6407 δ η x _ ty aux_sym_3843 aux_sym_638 q h (((k η h η (Subgroup.mem_zpowers η)).1.2 x).2 aux_sym_1771.1)
  exact ⟨η', k η h, k η' h', a⟩
theorem aux_lem_21722 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_9412 : auxDef_3965) (ub : aux_sym_9017) (fg : complexDef_19) (aux_sym_10730 : primeDef_192) (aux_sym_1168 : aux_sym_10087) (al : aux_sym_4729.M.auxDef_8567 ℱ S) (hb : aux_sym_4729.M.auxDef_14079 ℱ S) (st : aux_sym_4729.M.auxDef_4493 ℱ S)
    (aux_sym_3939 : aux_sym_4729.M.auxDef_8688 ℱ S) (aux_sym_2926 : aux_sym_4729.M.primeDef_43 ℱ S) (aux_sym_8675 : aux_sym_4729.M.complexDef_243 ℱ S) (fx : aux_sym_4729.M.AuxNs3461 ℱ) (aux_sym_6360 : aux_sym_4729.M.coprimeDef_10 ℱ S) (aux_sym_4428 : aux_sym_4729.M.coprimeDef_26 ℱ S) (rec : aux_sym_4729.M.auxDef_3463 ℱ S) (aux_sym_9054 : aux_sym_4729.M.auxDef_3736 ℱ S) :
    aux_sym_4729.M.aux_sym_9228 (aux_sym_4729.aux_sym_8270 ℱ) S := by
  rintro D c 𝔱 _ T o m R aux_sym_490 z₀ rfl
  obtain ⟨M0, aux_sym_7414, is, -, _⟩ := z₀.aux_sym_6542
  have := aux_sym_10862.aux_sym_78 aux_sym_490.1.1
  have aux_sym_7269 := aux_sym_490.2.1
  obtain ⟨x, i, rfl, xs, z⟩ : ∃ x i, o.pr x = c ∧ aux_sym_4729.M.aux_sym_2741 m (ℱ (ℱ R)) x ∧ T.ev x (m.z i) = 1 := by
    obtain ⟨x, a, b⟩ := (aux_sym_8675 D _ 3 T o m R z₀).1 c (aux_sym_1168 D c 𝔱 aux_sym_7269).1 aux_sym_490.2.2.1
    obtain ⟨i, n⟩ := m.aux_sym_1398 x
    exact ⟨Units.mk0 _ (inv_ne_zero n) • x, i, (eq_of_complex_lem_887 _ x).trans a, .aux_decl_157 fun l => (aux_sym_6412.aux_sym_4673 _ x l).symm ▸
      aux_sym_10862.aux_lem_31527 (aux_sym_4729.AuxNs924.aux_lem_4805 (b.aux_decl_274 i)) (b.aux_decl_274 l), (aux_sym_6412.aux_sym_4673 _ x i).trans (inv_mul_cancel₀ n)⟩
  have aux_sym_638 := xs.aux_sym_138
  obtain ⟨r, -, aux_sym_5381, -, aux_sym_1168, den⟩ := fx.ex (aux_sym_9054 D _ 𝔱 3 T o m R aux_sym_490 z₀) (ℱ R)
  have := aux_sym_10862.mono aux_sym_1168
  obtain ⟨Δ, -, aux_sym_3682, -⟩ := (aux_sym_6360 D _ 3 T o m R z₀).1 r 3 ⊤
  refine aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 den (aux_sym_2926 D _ 3 T o m (ℱ (ℱ (ℱ R))) z₀.up _ 𝔱 r aux_sym_490.up (rec D _ _ 𝔱 R rfl aux_sym_490).up aux_sym_5381 (by omega) den.up))
    (aux_sym_4729.M.aux_lem_18178 (hb D _ 3 T o m R z₀ _ 𝔱 aux_sym_490) (aux_sym_4729.M.aux_lem_18178 (st D (S.C D) _ 𝔱 R rfl aux_sym_490) (aux_sym_3939 D _ 𝔱 3 T o m R aux_sym_490 z₀ rfl)))) (aux_sym_4729.M.aux_lem_19645 (aux_sym_4729.M.aux_lem_22987
    (aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_lem_22582 al rfl aux_sym_490.1) (aux_sym_4428 D _ 3 T o m R z₀)) (aux_sym_4729.M.aux_lem_22987 (aux_sym_8675 D _ 3 T o m R z₀).2 (aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_lem_24926 (aux_sym_4729.M.aux_mem_lem_972 aux_sym_10862 (ℱ (ℱ R)) D.n aux_sym_5381.pos))
      (aux_sym_4729.M.aux_lem_24926 xs.aux_sym_283)))))) ?_
  rintro p v hp ⟨⟨⟨den, aux_sym_1028⟩, hb, st, aux_sym_3939⟩, ⟨aux_sym_2926, aux_sym_4428⟩, aux_sym_8675, al, pt⟩ δ ty
  obtain ⟨I, τ, aux_sym_1771⟩ := (aux_sym_9412 T m v.V p aux_sym_8675.1 x).1 pt
  obtain ⟨s, Φ, B, -⟩ := aux_sym_1028 δ x I τ ty rfl aux_sym_638 aux_sym_1771
  refine ⟨?_, st _ ty, fun s' Φ' y I' τ' b c h => aux_sym_3939 δ x y i ty rfl z c.1
    (fg T m v.V p aux_sym_8675.1 _ δ s Φ x I τ s' Φ' y I' τ' (hb δ ty).2 (hb δ ty).1 B b c h)⟩
  obtain ⟨j, h, h1, h2, h3⟩ := ub T m v.V p aux_sym_8675.1 _ δ s Φ x I τ (hb δ ty).2 (hb δ ty).1 B
  obtain ⟨k, f, f1, f2⟩ := (aux_sym_8675.2.2.2.1 rfl).2 j h.1 h.2 h1
  refine ⟨k, f, f1, by_contra fun n => h2 (den Δ x aux_sym_3682 rfl pt h fun η l t u => ?_), fun y un => ?_⟩
  · obtain ⟨j, q⟩ := ((aux_sym_3682 η).1 l).1
    have := (((aux_sym_4428 aux_sym_2926 _ (coprime_of_prime_lem hp (aux_lem_21119 al j)) (.inl (aux_lem_21119 al j)) η q η (Subgroup.mem_zpowers η)).1.2 x).2 pt).aux_sym_303 u
    exact aux_sym_9905 (m.aux_mem_lem_930 this.1 _ h.2) fun e => n ⟨_, (f2 _ this).2 e⟩
  obtain ⟨y, rfl⟩ := o.im.1.ge un.choose_spec.1.1
  obtain ⟨t, aux_sym_10818⟩ := (aux_sym_8675.2.1 y).1 ⟨_, un.choose_spec.1⟩
  rw [← eq_of_complex_lem_887 t y] at un ⊢
  obtain ⟨g, a, b, d⟩ := h3 _ aux_sym_10818 ((f2 _ aux_sym_10818).1 un)
  obtain ⟨γ, q, e⟩ := (aux_iff_lem_387 is).1 a
  replace aux_sym_10730 := fun y' => aux_sym_10730 D _ 3 T o m M0 aux_sym_7414 is rfl p v _ y' hp aux_sym_10818
  refine ⟨γ, q, by simpa only [o.eqv (δ * g), map_mul, e] using (aux_sym_10730 _).1 b, fun β l u => ?_⟩
  obtain ⟨β, rfl⟩ := (o.inj.2 β).2 ⟨p, l.1⟩
  obtain ⟨γ', q', e'⟩ := (aux_iff_lem_387 is).1 (d β l ((aux_sym_10730 _).2 (by rwa [o.eqv β])))
  exact ⟨γ', q', ((congrArg₂ (fun a b => a * (o.mat δ * b)) e'.symm e.symm).trans (by rw [← map_mul, ← map_mul, inv_mul_cancel_right])).symm⟩
end aux_sym_6671.aux_sym_9823
namespace aux_sym_6671.aux_sym_9823
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64.P aux_sym_6671.aux_sym_3000 aux_sym_6671.aux_sym_3000.Q aux_sym_6671.AuxNs6498.AuxNs6648
open aux_sym_6671.aux_sym_2902 hiding k
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_6058 aux_sym_79 aux_decl_38)
open LT.A (aux_injective_lem_170 aux_eq_lem_7569 complex_eq_lem_416)
variable {D : AuxStruct54} {c : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n} {δ : aux_sym_5046 D.n ℚ}
theorem ring_hom_complex_iff_lem_6 {ℱ : ℕ → ℕ} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) {R} (B : aux_sym_4729.aux_sym_6058 R) {a : ℂ} (h₀ : aux_sym_4729.aux_sym_1701 R a) : aux_sym_4729.M.aux_sym_10112 (ℱ R) fun p v => a ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ,
    (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → v.V.valuation (a ^ p - a) < 1 → σ a = a := by
  have := aux_sym_10862.aux_sym_78 B
  have h := aux_sym_4729.M.aux_lem_1861 h₀
  refine aux_sym_4729.M.of_prime_lem_76 (aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_mem_lem_838 h₀) (aux_sym_4729.M.aux_lem_13018 fun b : {b : ℂ // aux_sym_4729.aux_sym_1701 R b} => aux_sym_4729.M.aux_mem_lem_838 (aux_sym_4729.AuxNs924.aux_lem_4805 (aux_sym_10862.aux_lem_13541 b.2 h₀))))
    fun p v hp ⟨r, k⟩ => ⟨r, fun σ s l => ?_⟩
  have := Fact.mk hp
  have := aux_lem_21176 hp v.lt
  obtain ⟨n, q⟩ := (mem_bot_iff_intCast p (IsLocalRing.ResidueField v.V)).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2
    (show IsLocalRing.residue v.V ⟨a, r⟩ ^ p = _ from sub_eq_zero.1 (by rw [← map_pow, ← map_sub]; exact (aux_iff_lem_1633 _).2 l)))
  have q : v.V.valuation (a - n) < 1 := (aux_iff_lem_1633 ((⟨a, r⟩ : v.V) - (n : v.V))).1 (by rw [map_sub, map_intCast, q, sub_self])
  have q' : v.V.valuation (σ (a - n)) < 1 := aux_sym_236.2 ((aux_sym_236.1 q).imp (fun z => by rw [z, map_zero]) fun z t =>
    z ((s _ (h.sub (isAlgebraic_int n)).inv).1 (map_inv₀ σ _ ▸ t)))
  have := v.V.valuation.map_sub_lt q' q
  rw [map_sub σ, map_intCast, sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.1 ((aux_sym_236.1 this).resolve_right fun z => z (k ⟨σ a, (aux_sym_4729.K.AuxNs366.aux_sym_1298 R a h₀).2.2.2.1 σ⟩))
theorem ring_hom_complex_iff_lem_3 {ℱ : ℕ → ℕ} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) {R} (B : aux_sym_4729.aux_sym_6058 R) : aux_sym_4729.M.AuxStruct50 (ℱ R) fun _ v => ∀ σ : ℂ ≃+* ℂ,
    (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → ∀ a ∈ aux_sym_4729.M.aux_sym_10787 R, σ a = a :=
  aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_12906 R) (aux_sym_4729.M.aux_lem_19645 (aux_sym_4729.M.aux_lem_13018 fun a : {a : ℂ // aux_sym_4729.aux_sym_1701 R a} => ring_hom_complex_iff_lem_6 aux_sym_10862 B a.2))) (fun _ _ _ ⟨s, h⟩ σ k =>
    aux_sym_4729.M.eq_of_ring_hom_complex_lem_9 fun a t => (h ⟨a, t⟩).2 σ k (s _ (aux_sym_4729.M.aux_mem_lem_1024 t) (h ⟨a, t⟩).1)) (max_le (aux_sym_10862.aux_sym_3 R) le_rfl)
theorem aux_lem_5609 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (fn : auxDef_5492) (aux_sym_5630 : auxDef_10135) (aux_sym_1168 : aux_sym_10087) (cn : aux_sym_4729.M.finsetCardDef_5 ℱ) (aux_sym_3081 : aux_sym_4729.M.AuxNs3633 ℱ S) : aux_sym_4729.M.auxDef_4493 (aux_sym_4729.aux_sym_8270 ℱ) S := by
  intro D C c 𝔱 R e₀ aux_sym_490
  have := aux_sym_10862.aux_sym_78 aux_sym_490.1.1
  have aux_sym_7269 := aux_sym_490.2.1
  have fx := aux_sym_3081.at e₀ aux_sym_490.1 aux_sym_4729.M.aux_sym_862 (aux_sym_1168 D c 𝔱 aux_sym_7269).1 aux_sym_490.2.2.1
  refine aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (cn D c 𝔱 3 R aux_sym_490 aux_sym_4729.M.aux_sym_862) (ring_hom_complex_iff_lem_3 aux_sym_10862 (show 65536 ≤ ℱ R by omega))) ?_
  rintro p v hp ⟨cn, aux_sym_3939⟩ δ ty _ ⟨γ, a, γ', a', rfl⟩
  have h := (cn δ ty).1
  have b := (aux_mem_lem_280 (aux_mem_lem_280 h a).2 a').1
  refine ⟨(pow_one p).symm ▸ b.1, b.2.1, fun σ β y y' y'' u u'' s n n'' li => ?_⟩
  obtain ⟨u₀, n₀⟩ := (fx σ (aux_sym_3939 σ s)).2.1
  obtain ⟨u₁, w, n₁, -⟩ := (aux_lem_419 D (auxDef_13783 C) σ _ _ u₀ n₀).1
  obtain ⟨u', w', -⟩ := (aux_lem_419 D (auxDef_13783 C) σ _ _ u n).1
  have m₁ := aux_lem_28250 n a
  have m₂ := aux_lem_28250 n'' (inv_mem a')
  rw [← aux_eq_lem_2869, ← aux_lem_12298, ← mul_assoc, (aux_eq_lem_12538 γ').1, one_mul, aux_lem_12298, aux_eq_lem_2869, inv_inv] at m₂
  obtain ⟨y₂, t, n₂, e⟩ := (auxDef_13783 C).tot _ σ _ _ u₀ (Nat.mul_pos three_pos (pow_pos hp.pos 2)) (Dvd.intro _ rfl) n₀ _ (C.wf _ _ _ _ m₁).1
  obtain ⟨r, n₃, l, -⟩ := aux_sym_6671.aux_sym_7922.aux_sym_192 fn h.1 h.1 three_pos dvd_rfl w.c w.symm.c w.i (aux_eq_lem_11258 aux_sym_5630 aux_sym_7269 n₀ h.1.2.1 ty.2.1) n₂ m₂ e
    (by simpa using aux_sym_6724 (C.wf _ _ _ _ m₂).2.2.1 (C.wf _ _ _ _ n₁).2.2.1)
  obtain ⟨γ₁, g₁, -, e₁⟩ := aux_lt_lem_509 m₁ n₂
  obtain ⟨γ₂, g₂, -, e₂⟩ := aux_lt_lem_509 n₃ m₂
  replace e₁ := aux_sym_3133 e₁
  replace e₂ := aux_sym_3133 e₂
  rw [aux_iff_lem_888 (aux_sym_6375 n₂) (aux_sym_6375 n₃)] at l
  rw [aux_iff_lem_888 (aux_sym_6375 n) (aux_sym_6375 n'')] at li
  simp only [aux_eq_lem_308, aux_lem_10617] at e₁ e₂
  refine ⟨γ₁, g₁, γ₂, g₂, aux_lem_8156 ?_⟩
  rw [← mul_one (aux_sym_7848 β), ← w'.i, ← mul_assoc, ← li, aux_eq_lem_11842, aux_eq_lem_11842, aux_eq_lem_11842, aux_eq_lem_11842, ← mul_assoc (aux_sym_41 u''), e₂, mul_assoc, mul_assoc,
    mul_assoc, ← mul_assoc (aux_sym_41 r), l, e₁, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (aux_sym_7848 (aux_sym_3395 γ⁻¹.1)), ← aux_eq_lem_11842, (aux_eq_lem_12538 γ).1, aux_eq_lem_885,
    one_mul, w'.i, mul_one]
end aux_sym_6671.aux_sym_9823
namespace aux_sym_6671.aux_sym_9823.aux_sym_10149
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_3000 aux_sym_6671.L
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_6058 aux_sym_3395 aux_decl_38 aux_sym_79 AuxNs104)
open aux_sym_2902 (AuxNs6696 aux_sym_41 aux_sym_7848 aux_eq_lem_308 aux_lem_10617 aux_sym_3133 aux_lem_25729 aux_eq_lem_8362 aux_iff_lem_1224 aux_iff_lem_888 aux_eq_lem_11842 aux_eq_lem_885 aux_lem_8156)
theorem aux_lem_28514 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (fn : auxDef_5492) (ex : aux_sym_6570.primeComplexDef_15) (aux_sym_1168 : aux_sym_10087) (cn : aux_sym_4729.M.finsetCardDef_5 ℱ) (aux_sym_3939 : aux_sym_4729.M.AuxNs3461 ℱ) (aux_sym_3081 : aux_sym_4729.M.AuxNs3633 ℱ S) (nm : aux_sym_4729.M.aux_sym_941 ℱ S) :
    aux_sym_4729.M.auxDef_13518 (aux_sym_4729.aux_sym_8270 ℱ) S := fun D C M T o m R z₀ c 𝔱 aux_sym_490 r => by
  obtain ⟨M0, aux_sym_7414, is, _, -⟩ := z₀.aux_sym_6542
  have := aux_sym_10862.aux_sym_78 aux_sym_490.1.1
  have b := aux_sym_490.2.1
  have k := aux_sym_3081.at z₀.eq aux_sym_490.1 z₀.aux_sym_326 (aux_sym_1168 D c 𝔱 b).1 aux_sym_490.2.2.1
  have fx : aux_sym_4729.M.AuxStruct50 (ℱ (ℱ R)) fun p v => ∀ σ, aux_sym_3981 v.V p σ → σ (C.ζ M) = C.ζ M ∧ ∀ a ∈ aux_sym_4729.M.aux_sym_10787 (ℱ R), σ a = a :=
    aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_12906 (ℱ R)) (aux_sym_4729.M.aux_lem_27277 (aux_sym_3939.aux_decl_371 (ℱ R)))) fun _ _ _ h σ s =>
      ⟨h.2 σ (.inr ⟨h.1, s⟩) _ (aux_sym_4729.M.aux_mem_lem_1024 (nm D C R z₀.eq aux_sym_490.1 M z₀.aux_sym_326).ζ), h.2 σ (.inr ⟨h.1, s⟩)⟩
  refine aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 fx (aux_sym_4729.M.aux_lt_lem_747 M)) (aux_sym_4729.M.aux_lem_18178 r.1.2 (cn D c 𝔱 M R aux_sym_490 z₀.aux_sym_326)))
    fun p v hp ⟨⟨fx, aux_sym_7269⟩, rc, hh⟩ δ η x d ty e aux_sym_5026 co h pt => ?_
  obtain ⟨σ, s⟩ := ex p v.V hp v.lt
  obtain ⟨u, mu⟩ := (k σ (fx σ s).2).2.1
  obtain ⟨a, a'⟩ := C.ex M σ M0 aux_sym_7414 (fx σ s).1
  obtain ⟨z, w, aux_sym_4542, g⟩ := a _ (h.2.1.2 c b.1.1)
  obtain ⟨β, h', l, rfl⟩ := aux_sym_8784 fn h mu aux_sym_4542
  obtain ⟨η', rfl⟩ := (o.inj.2 β).2 ⟨d, h'⟩
  have q := ((rc (M * d * d) 0 (((Nat.coprime_of_lt_prime M0.ne' aux_sym_7269 hp).symm.mul_left co).mul_left co)).2 _ ty σ u s mu).1
  rw [pow_zero, mul_one] at q
  have q := aux_lem_4045 (aux_lem_4045 (aux_lem_10507 q (aux_iff_lem_2089.1 h').2.2.2.2.1.choose_spec (aux_iff_lem_2089.1 h).2.2.2.2.2.choose_spec)
    (aux_lem_3658 h h' (aux_sym_6375 mu) (aux_sym_6375 aux_sym_4542) l M0)) (aux_lem_14416 g)
  obtain ⟨t, ht⟩ := aux_sym_7313 (σ := σ) is (x := η • x) (x' := η' • x) (by rw [o.eqv, o.eqv, e]; exact a' _ _ _ aux_sym_4542 g)
  refine ⟨η', h', ?_, pt, t, fun i => ht i ▸ s _ (pt.1 i) ?_⟩
  · rw [map_mul, map_mul, aux_eq_lem_1336]
    exact ⟨of_prime_coprime_lem_4 hp v co h' (aux_lem_33225 h) (hh _ ty).1.1 q, aux_sym_1308 ▸ q, d, _, _, co, h, h', by rw [mul_assoc, aux_eq_lem_14076 h, mul_one]⟩
  · have := m.aux_lem_29301 aux_sym_5026 (T.ρ η⁻¹ (m.z i))
    rwa [← T.aux_sym_2867 η, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at this
end aux_sym_6671.aux_sym_9823.aux_sym_10149
