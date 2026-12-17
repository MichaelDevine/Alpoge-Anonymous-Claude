import Proofs.Derivation.DerivationPolyLinIndepLt
import Proofs.Matrix.MatrixRingHomAlgHom11
import Proofs.Matrix.MatrixSubmoduleLinearMapEq58

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_9823
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs64.P aux_sym_6671.aux_sym_3000 aux_sym_6671.aux_sym_3000.Q
open aux_sym_6671.aux_sym_2902.AuxStruct26 (aux_eq_lem_7136)
open aux_sym_6671.aux_sym_2902 (aux_sym_3395 aux_sym_6933 aux_lem_4726 aux_lem_30736 aux_sym_6724 aux_sym_9260 auxDef_13783)
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_6058 aux_sym_79)
open aux_sym_6570 (aux_decl_241 aux_sym_8003)
variable {D : AuxStruct54} {p M : ℕ} {γ : aux_sym_5527 D.n} {δ β : aux_sym_5046 D.n ℚ}

theorem aux_eq_lem_12538 (γ : aux_sym_5527 D.n) : aux_sym_3395 γ⁻¹.1 * aux_sym_3395 γ.1 = 1 ∧ aux_sym_3395 γ.1 * aux_sym_3395 γ⁻¹.1 = 1 :=
  ⟨by rw [← aux_eq_lem_7136, Units.inv_mul, aux_sym_1308], by rw [← aux_eq_lem_7136, Units.mul_inv, aux_sym_1308]⟩
theorem aux_sym_6640 (h : γ ∈ D.aux_sym_5807 M) : aux_sym_10430 D D 1 (aux_sym_3395 γ.1) := ⟨one_pos, (aux_exists_lem_302 h).choose_spec.2.1, aux_sym_3395 γ⁻¹.1, (aux_exists_lem_302 (inv_mem h)).choose_spec.2.1,
  (aux_eq_lem_12538 γ).1, (aux_eq_lem_12538 γ).2, fun i j => by simp⟩
theorem aux_mem_lem_280 (b : β ∈ aux_decl_241 D p M δ) (h : γ ∈ D.aux_sym_5807 M) : aux_sym_3395 γ.1 * β ∈ aux_decl_241 D p M δ ∧ β * aux_sym_3395 γ.1 ∈ aux_decl_241 D p M δ := by
  obtain ⟨a, b, d, η, η', c, k, k', e⟩ := b
  have q : Eqv p M (aux_sym_3395 γ.1) 1 := aux_sym_1308 (n := D.n) ▸ aux_lem_14416 (aux_sym_8451 h)
  exact ⟨⟨one_mul p ▸ MatrixSubmoduleNs17.aux_lem_5129 (aux_sym_6640 h) a, MatrixSubmoduleNs17.aux_lem_2003 q b, d, η, _, c, k, one_mul d ▸ MatrixSubmoduleNs17.aux_lem_5129 (aux_sym_6640 h) k', by rw [mul_assoc, e, mul_assoc]⟩,
    mul_one p ▸ MatrixSubmoduleNs17.aux_lem_5129 a (aux_sym_6640 h), MatrixSubmoduleNs17.aux_lem_2003 b q, d, _, η', c, one_mul d ▸ MatrixSubmoduleNs17.aux_lem_5129 (aux_sym_6640 (inv_mem h)) k, k', by
      rw [mul_assoc, ← mul_assoc (aux_sym_3395 _), (aux_eq_lem_12538 γ).2, one_mul, e]⟩
theorem aux_sym_6026 : auxDef_2351 := by
  classical
  intro _ cn D C M T o m M0 aux_sym_7414 is c 𝔱 aux_sym_7269
  refine of_prime_lem_42 (cn D c 𝔱 M aux_sym_7269 M0 aux_sym_7414) fun p v _ h δ ty => ?_
  obtain ⟨a, S, n, k⟩ := h _ ty
  refine ⟨a, fun β b g l => ?_, S.preimage o.mat o.inj.1.injOn, (Finset.card_le_card_of_injOn o.mat
    (fun _ h => Finset.mem_preimage.1 h) o.inj.1.injOn).trans_lt (o.can.2 ▸ n), fun β b => ?_⟩
  · obtain ⟨γ, q, e⟩ := (aux_iff_lem_387 is).1 l
    simp only [Set.mem_preimage, map_mul, e]; exact aux_mem_lem_280 b q
  obtain ⟨t, t1, t2, γ, q, e⟩ := k _ b
  obtain ⟨t, rfl⟩ := (o.inj.2 t).2 ⟨p, t2.1⟩
  exact ⟨t, Finset.mem_preimage.2 t1, (aux_iff_lem_387 is).2 ⟨γ, q, by rw [map_mul, e, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩⟩
theorem prod_lt_of_complex_lem_2 {ι : Type} [Fintype ι] {V : ValuationSubring ℂ} {a b : ι → ℂ} (h : ∀ i, a i ∈ V ∧ b i ∈ V ∧ V.valuation (a i - b i) < 1) :
    V.valuation (∏ i, a i - ∏ i, b i) < 1 := by
  have := Finset.prod_induction (s := Finset.univ) (fun i => (a i, b i)) (fun q => q.1 ∈ V ∧ q.2 ∈ V ∧ V.valuation (q.1 - q.2) < 1)
    (fun x y u v => ⟨mul_mem u.1 v.1, mul_mem u.2.1 v.2.1, by
      convert V.valuation.map_add_lt (aux_sym_6681 u.1 v.2.2) (small u.2.2 v.2.1) using 2
      simp only [Prod.fst_mul, Prod.snd_mul]; ring⟩) ⟨one_mem _, one_mem _, by simp⟩ fun i _ => h i
  simpa only [Prod.fst_prod, Prod.snd_prod] using this.2.2
theorem aux_lem_9427 : primeDef_192 := by
  classical
  rintro D C _ T o m - - is rfl p v x x' hp pt
  obtain ⟨a, e, aux_sym_7313, -, χ⟩ := is.aux_sym_7313
  simp only [aux_lem_7875] at aux_sym_7313
  have k : ∀ y i, C.θ 3 (o.pr y) i ≠ 0 → ∀ l, T.ev y (m.z l) = T.ev y (m.z (e.symm fun _ => i)) *
      ∏ j, C.θ 3 (o.pr y) (e l j) / C.θ 3 (o.pr y) i := fun y i n l => by
    obtain ⟨s, h⟩ := aux_sym_7313 y
    simp only [h, Equiv.apply_symm_apply, Finset.prod_div_distrib, mul_assoc]
    rw [mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n)]
  refine ⟨fun ⟨_, u, h⟩ => ?_, fun ⟨i, c, c', h⟩ => ⟨pt, T.ev x (m.z (e.symm fun _ => i)) ^ p / T.ev x' (m.z (e.symm fun _ => i)), fun l => ?_⟩⟩
  · obtain ⟨c, c1, c2⟩ := (aux_sym_6412.aux_iff_lem_218.1 pt).2
    obtain ⟨l, l1⟩ := aux_sym_6412.aux_decl_429 c1
    obtain ⟨i, i0, aux_sym_7635⟩ := aux_sym_226 v.V (C.θ 3 (o.pr x)) ⟨e l 0, fun z => (aux_iff_lem_1376.1 (c2 l l1)).1 (by
      obtain ⟨s, h⟩ := aux_sym_7313 x
      rw [h, Finset.prod_eq_zero (Finset.mem_univ 0) z, mul_zero])⟩
    have q := fun l r => aux_lem_9223 (pt.1 _) (prod_mem fun j _ => aux_sym_7635 (e l j)) (k x i i0 l ▸ c2 l r)
    have u1 := aux_sym_3679 (by rw [map_pow, (q l l1).1, one_pow]) (h (e.symm fun _ => i))
    have aux_sym_4725 : C.θ 3 (o.pr x') i ≠ 0 := fun z => (aux_iff_lem_1376.1 u1).1 (by obtain ⟨s, h⟩ := aux_sym_7313 x'; simp [h, z])
    have f : ∀ j, v.V.valuation (C.θ 3 (o.pr x') j / C.θ 3 (o.pr x') i - (C.θ 3 (o.pr x) j / C.θ 3 (o.pr x) i) ^ p) < 1 := fun j => by
      have := h (e.symm (Fin.cons j fun _ => i))
      rw [k x i i0, k x' i aux_sym_4725] at this
      simp only [Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, div_self i0, div_self aux_sym_4725, Finset.prod_const_one,
        mul_one] at this
      rw [← aux_eq_lem_12579 u1]
      convert v.V.valuation.map_sub_lt this (small (h (e.symm fun _ => i)) (pow_mem (aux_sym_7635 j) p)) using 2
      ring
    obtain ⟨A, A1, A2⟩ := ((χ c).1 c1).2
    have t : ∀ j ∈ A, v.V.valuation (C.θ 3 (o.pr x) j / C.θ 3 (o.pr x) i) = 1 := fun j r => by
      obtain ⟨l, r', n, rfl⟩ := A2 j r
      have := (q l r').2
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ n)] at this
      exact (aux_lem_9223 (aux_sym_7635 _) (prod_mem fun j _ => aux_sym_7635 _) this).1
    exact ⟨i, ⟨aux_sym_3720 x, i0, aux_sym_7635, A, A1, t⟩, ⟨aux_sym_3720 x', aux_sym_4725, fun j => by simpa using add_mem (aux_sym_5023 (f j)) (pow_mem (aux_sym_7635 j) p), A, A1,
      fun j r => aux_sym_3679 (by rw [map_pow, t j r, one_pow]) (f j)⟩, f⟩
  obtain ⟨n, n0⟩ := m.aux_sym_1398 x'
  rw [k x i c.2.1 l, k x' i c'.2.1 l, ← mul_assoc, div_mul_cancel₀ _ (left_ne_zero_of_mul (k x' i c'.2.1 n ▸ n0)), mul_pow, ← mul_sub,
    ← Finset.prod_pow]
  exact aux_sym_6681 (pow_mem (pt.1 _) p) (prod_lt_of_complex_lem_2 fun j => ⟨c'.2.2.1 _, pow_mem (c.2.2.1 _) p, h _⟩)
theorem aux_sym_400 (aux_sym_2 : aux_sym_2962.aux_sym_6966) (e2 : aux_sym_2962.complexEventuallyNhdsDef_17) : auxDef_3013 := by
  rintro _ _ aux_sym_3795 aux_sym_8675 aux_sym_3939 aux_sym_3081 aux_sym_1168 aux_sym_6360 mk rec aux_sym_9957 S al D c 𝔱 _ T o m aux_sym_7269 M0 aux_sym_7414 is rfl
  obtain ⟨x₀, rfl, r⟩ := (aux_sym_8675 D _ 3 T o m M0 aux_sym_7414 is).1 c (aux_sym_1168 D c 𝔱 aux_sym_7269).1
  obtain ⟨E, ev⟩ := aux_lem_15457 aux_sym_2 e2 aux_sym_3795 aux_sym_8675 aux_sym_6360 mk is
  refine of_prime_lem_42 (aux_lem_18178 (aux_lem_18178 (rec D (S.C D) _ 𝔱 ⟨S⟩ aux_sym_7269).1.2 (aux_sym_9957 S al D _ 𝔱 3 T o m aux_sym_7269 M0 aux_sym_7414 is))
    (aux_lem_18178 (aux_lem_19645 ev) (aux_sym_773 aux_sym_3939 aux_sym_3081 is r (aux_sym_1168 D _ 𝔱 aux_sym_7269).1).2)) ?_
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
theorem aux_eq_lem_6230 {c : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n} (h : c ∈ aux_sym_4713 𝔱) (k : ∀ a ∈ 𝔱, δ *ᵥ a = a) : aux_sym_79 (D' := D) δ c = c :=
  (Submodule.span_le.2 (by
    rintro _ ⟨a, r, rfl⟩
    exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ a i).symm.trans (congrArg (Rat.cast : ℚ → ℝ) (congrFun (k a r) i))) :
      aux_sym_4713 𝔱 ≤ LinearMap.eqLocus (δ.map (Rat.cast : ℚ → ℝ)).mulVecLin .id) h
theorem aux_lem_13919 (S : aux_sym_10109) (al : ∀ S, AuxNs6498.auxDef_8567 S) : aux_sym_6570.auxDef_11807 := fun D C => by
  classical
  simpa only [Function.update_self] using aux_lem_22582 (al ⟨Function.update S.C D C⟩) D
theorem aux_sym_9932 (aux_sym_8744 : auxDef_9884) : auxDef_4523 := by
  intro n1 hb aux_sym_6407 aux_sym_2926 aux_sym_8675 aux_sym_6360 aux_sym_4428 D C M T o m M0 aux_sym_7414 is c 𝔱 r aux_sym_7269 rec aux_sym_5381 _ den
  obtain ⟨Δ, -, aux_sym_3682, -⟩ := (aux_sym_6360 D C M T o m M0 aux_sym_7414 is).1 r M ⊤
  refine of_prime_lem_42 (aux_lem_18178 (aux_lem_18178 den (aux_lem_18178 (hb D C M T o m M0 aux_sym_7414 is c 𝔱 aux_sym_7269) (aux_sym_6407 D C M T o m M0 aux_sym_7414 is c 𝔱 aux_sym_7269 rec))) (aux_lem_19645 (aux_lem_22987
    (aux_lem_22987 (aux_sym_2926 D C) (aux_sym_4428 D C M T o m M0 aux_sym_7414 is)) (aux_lem_22987 (aux_sym_8675 D C M T o m M0 aux_sym_7414 is).2 (aux_lem_24926 (aux_mem_lem_972 D.n aux_sym_5381.pos)))))) ?_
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
theorem aux_sym_1952 : auxDef_4970 := by
  rintro aux_sym_1704 aux_sym_9412 ub fg hb st aux_sym_10730 aux_sym_3939 aux_sym_2926 aux_sym_8675 fx aux_sym_1168 aux_sym_6360 aux_sym_4428 rec aux_sym_9054 - S al D c 𝔱 _ T o m aux_sym_7269 M0 aux_sym_7414 is rfl
  obtain ⟨x, i, rfl, aux_sym_638, z⟩ : ∃ x i, o.pr x = c ∧ m.AuxNs243 aux_sym_4014 x ∧ T.ev x (m.z i) = 1 := by
    obtain ⟨x, a, b⟩ := (aux_sym_8675 D _ 3 T o m M0 aux_sym_7414 is).1 c (aux_sym_1168 D c 𝔱 aux_sym_7269).1
    obtain ⟨i, n⟩ := m.aux_sym_1398 x
    exact ⟨Units.mk0 _ (inv_ne_zero n) • x, i, (eq_of_complex_lem_887 _ x).trans a, fun l => (aux_sym_6412.aux_sym_4673 _ x l).symm ▸ mul_mem (inv_mem (b i)) (b l),
      (aux_sym_6412.aux_sym_4673 _ x i).trans (inv_mul_cancel₀ n)⟩
  obtain ⟨r, -, aux_sym_5381, aux_sym_1252, den⟩ := fx.2 _ (aux_sym_9054 S al D _ 𝔱 3 T o m aux_sym_7269 M0 aux_sym_7414 is) 3 M0
  obtain ⟨Δ, -, aux_sym_3682, -⟩ := (aux_sym_6360 D _ 3 T o m M0 aux_sym_7414 is).1 r 3 ⊤
  refine of_prime_lem_42 (aux_lem_18178 (aux_lem_18178 (aux_lem_18178 den (aux_sym_2926 D _ 3 T o m M0 aux_sym_7414 is _ 𝔱 r aux_sym_7269 (rec D _ _ 𝔱 ⟨S⟩ aux_sym_7269) aux_sym_5381 aux_sym_1252 den))
    (aux_lem_18178 (hb D _ 3 T o m M0 aux_sym_7414 is _ 𝔱 aux_sym_7269) (aux_lem_18178 (st D (S.C D) _ 𝔱 aux_sym_7269) (aux_sym_3939 S al D _ 𝔱 3 T o m aux_sym_7269 M0 aux_sym_7414 is rfl)))) (aux_lem_19645 (aux_lem_22987
    (aux_lem_22987 (aux_lem_22582 al D) (aux_sym_4428 D _ 3 T o m M0 aux_sym_7414 is)) (aux_lem_22987 (aux_sym_8675 D _ 3 T o m M0 aux_sym_7414 is).2 (aux_lem_22987 (aux_lem_24926 (aux_mem_lem_972 D.n aux_sym_5381.pos))
      (aux_lem_24926 ((aux_sym_1704 T m m).2 x aux_sym_638))))))) ?_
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
