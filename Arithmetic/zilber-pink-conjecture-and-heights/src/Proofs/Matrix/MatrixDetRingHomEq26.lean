import Proofs.Valuation.ValuationMatrixDetEq15
import Proofs.Matrix.MatrixRingHomSubgroupExists

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_5412
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000.Q MvPowerSeries
open aux_sym_6671.aux_sym_3000.P hiding aux_sym_326
open aux_sym_6671.aux_sym_2902 (aux_sym_3395 aux_sym_6933 aux_lem_4726 auxDef_13783)
open aux_sym_6671.AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_decl_38 aux_sym_79)
variable {D : AuxStruct54} {p d : ℕ} {V : ValuationSubring ℂ} {C : D.AuxNs171} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {g : T.G} {s : ℂˣ} {x : T.X}
  {Φ : aux_sym_5908 T} {I : aux_sym_6119 m} {τ : aux_sym_2678 T} {σ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ}

theorem aux_sym_4673 (t : ℂˣ) (x : T.X) (i) : T.ev (t • x) (m.z i) = t.1 * T.ev x (m.z i) := (m.aux_sym_7014 i t x).trans (congrArg (· * _) (pow_one _))
theorem aux_sym_1588 (h : m.auxDef_5809 V) (x : T.X) : ∃ t : ℂˣ, m.aux_sym_3628 V (t • x) := by
  obtain ⟨c, k, n⟩ := ((m.aux_sym_8060 _).1 ⟨x, rfl⟩).1
  obtain ⟨i₀, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.aux_sym_9719.1.ne (by simpa using m.aux_sym_9719.2 _ k))
  obtain ⟨i, -, l⟩ := Finset.univ.exists_max_image (fun i => V.valuation (T.ev x (m.z i))) ⟨i₀, Finset.mem_univ _⟩
  have q' := V.valuation.pos_iff.1 ((V.valuation.pos_iff.2 (n _ r)).trans_le (l i₀ (Finset.mem_univ _)))
  have a : ∀ k, T.ev ((Units.mk0 _ q')⁻¹ • x) (m.z k) ∈ V := fun k => (V.valuation_le_one_iff _).1 (by
    rw [aux_sym_4673, map_mul, Units.val_inv_eq_inv_val, map_inv₀]; exact inv_mul_le_one_of_le₀ (l k (Finset.mem_univ _)) zero_le)
  obtain ⟨N, b, e⟩ := h i
  refine ⟨_, a, by_contra fun k => ?_⟩
  have := congrArg (fun f => V.valuation (T.ev ((Units.mk0 _ q')⁻¹ • x) f)) e
  simp only [map_pow, aux_sym_4673, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ q', map_one, one_pow, map_sum] at this
  refine this.symm.not_lt (V.valuation.map_sum_lt one_ne_zero fun c u => ?_)
  rw [map_mul, map_mul, mul_comm]
  exact mul_lt_one_of_lt_of_le (((V.valuation_le_one_iff _).2 (m.aux_mem_lem_930 (K := ⊤) a _ (m.aux_mem_lem_1651 V c))).lt_of_ne fun z => k ⟨c, u, z⟩)
    ((V.valuation_le_one_iff _).2 (m.aux_mem_lem_930 a _ (b c).2))
theorem aux_eq_lem_3534 (s : ℂˣ) (g : T.G) (y : T.X) (i) : T.ev (s • g • y) (m.z i) = s.1 * T.ev y (T.ρ g⁻¹ (m.z i)) := by rw [aux_sym_4673, aux_eq_lem_303, inv_inv]
theorem alg_hom_eq_lem_44 (b : aux_sym_5800 s g Φ) (a : s.1 ∈ aux_sym_4014) (i) : Φ (m.z i) = algebraMap aux_sym_4014 _ ⟨_, a⟩ * T.ρ g⁻¹ (m.z i) := aux_eq_lem_11073 fun y => by
  rw [b, aux_eq_lem_3534, map_mul, AlgHom.commutes]; rfl
theorem aux_eq_lem_10373 (g : T.G) : o.mat g * o.mat g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem aux_lem_14792 (h : aux_sym_10430 D D d (o.mat g)) : aux_sym_10430 D D d (o.mat g⁻¹) :=
  let ⟨_, a, b, _⟩ := aux_eq_lem_13270 h; left_inv_eq_right_inv b (aux_eq_lem_10373 g) ▸ a
theorem aux_lem_13989 (g : T.G) : D.Hom D (o.mat g) := ((o.inj.2 _).1 ⟨g, rfl⟩).elim fun _ h => h.2.1
theorem aux_lem_19745 (h : s • g • x = x) : aux_sym_79 (o.mat g) (o.pr x) = o.pr x := by rw [← o.eqv, ← eq_of_complex_lem_887 s, h]
section
variable (G : AuxStruct77 m V p) (c : auxDef_1495 m V x I τ) (r : m.AuxNs243 aux_sym_4014 x) (z : T.ev x (m.z (I 0)) = 1)
include G c r z
theorem aux_eq_lem_10027 (h : s • g • x = x) : s.1 * constantCoeff (τ (T.ρ g⁻¹ (m.z (I 0)))) = 1 ∧ s.1 ∈ aux_sym_4014 :=
  have a := (congrArg _ (c.2.2.1 _)).trans ((aux_eq_lem_3534 s g x _).symm.trans (h.symm ▸ z))
  ⟨a, eq_inv_of_mul_eq_one_left a ▸ inv_mem (coeff_mem_lem_16 G c r _ 0)⟩
omit r z in
theorem coeff_eq_lem_61 (f : ringHomComplexDef_15 C o m x σ) (n : C.AuxNs1714 σ (o.pr x) (o.pr x) u) {Ψ} (a : AuxStruct247 C o m 3 σ u Ψ) {F} (h : Ψ F = F) (b) :
    σ (coeff b (τ F)) = coeff b (τ F) := by
  obtain ⟨A, l, k⟩ := m.aux_lem_22754 fun _ : Unit => F
  obtain ⟨N, aux_sym_3759, q⟩ := (o.op A).1 l.op
  obtain ⟨t, w⟩ := a.2.2 N A aux_sym_3759 q x x u n aux_sym_6933
  obtain rfl := aux_sym_1362 (t := t) fun i => by rw [← f.1, ← w _ (aux_mem_lem_466 l.le (m.aux_sym_961 i)), a.2.1]
  exact (congrArg (coeff b) ((congrArg τ h).symm.trans (aux_sym_8248 G c l.op l.le a.1.1 a.2.1 (by simpa only [one_smul] using w) F (k ())))).symm
end
theorem aux_decl_78 (fn : auxDef_5492) (aux_sym_8899 : primeComplexDef_12) (aux_sym_3708 : auxDef_8215) (is : Is o 1 C 3 m) (G : AuxStruct77 m V p) (B : aux_sym_10325 m V p s g Φ x I τ) (z : T.ev x (m.z (I 0)) = 1)
    (f : ∀ σ, aux_sym_3981 V 1 σ → ringHomComplexDef_15 C o m x σ ∧ ∃ u, C.AuxNs1714 σ (o.pr x) (o.pr x) u ∧ ∀ M : ℕ, M.Coprime p → aux_sym_2711 M (u M) 1) : aux_sym_3340 m V p Φ τ :=
  fun i j b => aux_sym_8899 V p _ G.1 (aux_lt_lem_614 G) (coeff_mem_lem_16 G B.aux_sym_2728.1 B.aux_sym_2728.2 _ b) ((B.fr i).2 j b) fun σ F => by
  obtain ⟨f, u, n, u1⟩ := f σ F
  obtain ⟨Ψ, a⟩ := f.2 _ _ u n
  have k := aux_sym_3708 D C 3 T o m three_pos dvd_rfl is σ _ _ u Ψ g g n (C.wf _ _ _ _ n).2.2.1 a (of_prime_coprime_lem_6 fn G.1 n (aux_lem_13989 g) (aux_lem_19745 B.pb.2) u1)
  obtain ⟨q, al⟩ := aux_eq_lem_10027 G B.aux_sym_2728.1 B.aux_sym_2728.2 z B.pb.2
  have hs : σ s.1 = s.1 := by
    rw [eq_inv_of_mul_eq_one_left q, map_inv₀]; exact congrArg _ (coeff_eq_lem_61 G B.aux_sym_2728.1 f n a (k _) 0)
  rw [alg_hom_eq_lem_44 B.pb.1 al, alg_hom_eq_lem_44 B.pb.1 al j, mul_assoc, mul_assoc, ← mul_sub, map_mul, AlgHom.commutes, aux_lem_8131, coeff_C_mul, map_mul, hs,
    coeff_eq_lem_61 G B.aux_sym_2728.1 f n a (by simp only [map_sub, map_mul, map_pow, k, a.2.1])]
theorem aux_sym_187 (fn : auxDef_5492) (m0 : aux_sym_2902.aux_sym_67) (is : Is o 1 C 3 m) (hp : p.Prime) (v : aux_sym_360 p) (aux_sym_838 : p ≠ 3) (f : ringHomComplexDef_15 C o m x σ)
    (n : C.AuxNs1714 σ (o.pr x) (o.pr x) u) (u1 : ∀ M : ℕ, M.Coprime p → aux_sym_2711 M (u M) 1) {δ θ a : T.G} {i B} (h : aux_sym_10430 D D (p ^ i) (o.mat δ))
    (h' : aux_sym_10430 D D d (o.mat θ)) (c : d.Coprime p) (cm : Commute δ θ) (fx : s • θ • x = x)
    (b : (d : ℚ) • (o.mat θ - aux_sym_3395 (u (p ^ (2 * i + 1)))) = (p ^ (2 * i + 1) : ℚ) • aux_sym_3395 B) (l : a ∈ m.Γ ⊓ aux_sym_4629 θ m.Γ) :
    ∃ t : ℂ, ∀ j, σ (T.ev (δ⁻¹ • a • x) (m.z j)) = t * T.ev (θ • δ⁻¹ • a • x) (m.z j) := by
  obtain ⟨_, -, k⟩ := C.lin 3 σ _ _ u three_pos dvd_rfl n
  rw [← mul_smul δ⁻¹]
  obtain ⟨y, w, n', -⟩ := (k _ (aux_sym_3720 (o := o) ((δ⁻¹ * a) • x))).1
  obtain ⟨β, hb, aux_sym_3262, rfl⟩ := fn D D C C σ _ _ _ y u w (aux_lem_13989 (o := o) (δ⁻¹ * a)) n (o.eqv _ x ▸ n' : C.AuxNs1714 σ (aux_sym_79 _ _) y w)
  obtain ⟨u', wf, -⟩ := (m0 D (auxDef_13783 C) σ _ _ u n).1
  obtain ⟨γ, -, e⟩ := (aux_iff_lem_387 is).1 l.1
  obtain ⟨γ', r, e'⟩ := (aux_iff_lem_387 is (g := a * (θ * a⁻¹ * θ⁻¹))).1 (mul_mem l.1 (inv_mem l).2)
  obtain ⟨A₁, a₁⟩ := aux_lem_9608 (aux_lem_14792 h)
  obtain ⟨A₂, a₂⟩ := aux_lem_9608 h
  obtain ⟨T₁, t₁⟩ := aux_lem_9608 h'
  obtain ⟨T₂, t₂⟩ := aux_lem_9608 (aux_lem_14792 h')
  obtain ⟨G, q, aux_sym_8244⟩ := aux_sym_9676 (α' := o.mat (δ⁻¹ * a)⁻¹) (A₁ := A₁ * γ.1) (A₂ := γ⁻¹.1 * A₂) hp v
    ((Nat.coprime_primes Nat.prime_three hp).2 aux_sym_838.symm) aux_sym_3262 (aux_sym_6375 n) (aux_sym_6375 n') (C.wf _ _ _ _ n').2.2.1 u1
    (fun N z => ⟨_, (wf.inv N z).2⟩) (by rw [aux_sym_2902.AuxStruct26.aux_eq_lem_7136, a₁, ← e, map_mul, smul_mul_assoc])
    (by rw [aux_sym_2902.AuxStruct26.aux_eq_lem_7136, a₂, ← aux_eq_lem_11627 e, _root_.mul_inv_rev, inv_inv, map_mul, mul_smul_comm]) (aux_eq_lem_10373 _) t₁ t₂ c b (by
      have := aux_lem_22056 (aux_lem_11784 (aux_lem_14792 h)) (aux_lem_11784 h) (aux_lem_14416 (aux_sym_8451 r))
      rw [← e', aux_sym_1308, mul_one, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one] at this
      simp only [← map_mul]
      convert this using 2
      simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, cm.inv_right.eq])
  obtain ⟨η, r', rfl⟩ := aux_lem_24660 (aux_sym_4759 (q ▸ aux_lem_4254 (aux_lem_4254 (aux_lem_13989 _) (aux_lem_4254 (aux_lem_13989 _) (aux_lem_13989 _))) hb) aux_sym_8244) aux_sym_8244
  obtain ⟨g, r₁, e₁⟩ := aux_eq_lem_1537 is r'
  have y : aux_sym_79 β (o.pr x) = o.pr (g • θ • (δ⁻¹ * a) • x) := by
    rw [← mul_smul θ, o.eqv, o.eqv, e₁, q, ← aux_lem_12298, mul_assoc β, ← map_mul, ← map_mul, ← map_mul, ← mul_assoc, inv_mul_cancel_right,
      inv_mul_cancel_right, aux_lem_12298, aux_lem_19745 fx]
  obtain ⟨Ψ, a⟩ := f.2 _ _ w n'
  obtain ⟨t, mv⟩ := a.2.2 3 m.Γ three_pos (fun g γ r e => (aux_iff_lem_387 is).2 ⟨γ, r, e⟩) _ _ w (y ▸ show C.AuxNs1714 σ _ (aux_sym_79 β (o.pr x)) w from n') aux_sym_6933
  exact ⟨t, fun j => by rw [← mv _ (m.aux_sym_961 j), a.2.1, aux_sym_4673, ← T.aux_sym_2867 g (m.z j) (θ • (δ⁻¹ * _) • x), m.aux_sym_961 j g r₁]⟩
theorem aux_sym_6427 : auxDef_1470 := by
  intro _ m0 fn t1 aux_sym_9439 aux_sym_969 aux_sym_5325 inj aux_sym_676 tan aux_sym_10046 _ aux_sym_7513 aux_sym_7530 aux_sym_5026 aux_sym_7358 aux_sym_8899 aux_sym_2067 tor aux_sym_3708 aux_sym_3939 aux_sym_3081 aux_sym_1168 aux_sym_8463 aux_sym_6360 aux_sym_10685 rc D C 𝔱 one
  obtain ⟨ρ⟩ := aux_sym_676 D 𝔱 one
  obtain ⟨T, o, m, is⟩ := aux_sym_8097 aux_sym_9439 C
  obtain ⟨x, aux_sym_3843, r, h1, h2⟩ := coprime_complex_eq_lem_2 inj aux_sym_10046 aux_sym_7530 aux_sym_5026 tor aux_sym_8463 aux_sym_6360 one ρ is
  obtain ⟨N, aux_sym_5446, hN⟩ := complex_sum_eq_lem_75 ρ.e ρ.alg
  refine of_prime_lem_42 (aux_lem_18178 (aux_lem_18178 h2 (aux_lem_18178 (rc D C 𝔱 one).2 (aux_sym_10685 D 𝔱 one))) (aux_lem_19645 (aux_lem_22987 (aux_lem_22987 h1 (aux_lem_22987 aux_ne_lem_28
    (aux_sym_773 aux_sym_3939 aux_sym_3081 is r (aux_sym_3843 ▸ (aux_sym_1168 D _ 𝔱 one.1).1)).1)) (aux_lem_22987 (aux_sym_6360 D C 3 T o m three_pos dvd_rfl is).2.1
      (aux_lem_13018 fun i => aux_lem_13018 fun b => aux_lem_22987 (aux_mem_lem_838 (ρ.alg i b)) (aux_mem_lem_838 (aux_sym_5446 i b))))))) ?_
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
