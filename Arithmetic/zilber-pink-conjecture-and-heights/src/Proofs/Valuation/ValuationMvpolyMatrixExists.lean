import Proofs.Polynomial.PolyMatrixLocalRing5
import Proofs.MvPolynomial.MvpolyMatrixDet223

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2628.N
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K aux_sym_6671.aux_sym_4504.A aux_sym_6671.aux_sym_4504.aux_sym_10933 aux_sym_6671.aux_sym_4702
open AuxNs6498 (aux_sym_360 AuxStruct121 aux_sym_10430 aux_sym_79 aux_decl_38 aux_sym_3395 AuxStruct9)
open AuxNs64 (aux_sym_4592 aux_sym_10453 auxDef_1495)
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : AuxStruct23 C p} {d : ℕ} {a : AuxStruct121 e.v C e.s 3} {α : aux_sym_5046 D.n ℚ}
  {x : a.R →+* e.v.V} {y y' : aux_sym_3583 D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {u : ℕ → aux_sym_5046 D.n ℤ}

theorem aux_exists_lem_59 (m : a ∈ e.𝒜 3) (o : a.aux_sym_7508 x y E) (h : C.AuxNs1714 e.σ y y' u) : ∃ E', a.aux_sym_7508 (e.σ'.comp x) y' E' := by
  obtain ⟨-, X, s, -, q⟩ := (C.ex 3 _ three_pos dvd_rfl (e.aux_sym_9828.fix _ (.inl e.aux_sym_484.1)).1).2 _ _ _ h (C.wf _ _ _ _ h).2.2.1
  obtain ⟨i, f, co, -⟩ := e.F.fn 3 a m
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o
  exact exists_of_complex_lem_49 co m X (s := s * e.σ (C.θ 3 y i)) fun l => by
    rw [q, RingHom.comp_apply, e.aux_sym_484.2, t, mul_assoc, ← map_mul, mul_div_cancel₀ _ n]; rfl
theorem det_complex_eq_of_coprime_lem {δ₀} (c : d.Coprime p) (h : aux_sym_10430 D D d δ₀) (fx : aux_sym_79 δ₀ e.c = e.c) (hd : aux_sym_10430 D D p e.δ) (aux_sym_5846 : ∀ k, e.E₀ * aux_decl_38 δ₀ = aux_sym_3836 e k * e.E₀ →
    ∃ g, (p : ℂ) • (e.E₀ * aux_decl_38 e.δ) = aux_sym_3836 e (aux_sym_2935 p e.H e.μ _ * g) * e.E₀) : ∃ E' G, e.a₀.aux_sym_7508 (e.σ'.comp e.x₀) e.c E' ∧
      (p : ℂ) • (E' * aux_decl_38 e.δ) = aux_sym_3836 e G * e.E₀ ∧ IsRegular G.det ∧ ∃ g, G = aux_sym_2935 p e.H e.μ _ * g := by
  obtain ⟨m, o⟩ := e.fld_190
  obtain ⟨u, mk⟩ := (e.aux_sym_9828.fix _ (.inl e.aux_sym_484.1)).2
  obtain ⟨E', o'⟩ := aux_exists_lem_59 m o mk
  obtain ⟨k, E₁, o₁, q₁⟩ := aux_sym_8822 m c h (fx.symm ▸ o)
  obtain ⟨g, q⟩ := aux_sym_5846 k (aux_lem_361 m (fx ▸ o₁) o ▸ q₁)
  obtain ⟨k', t⟩ := aux_sym_8822 m c (aux_lem_3587 h.1) ((aux_lem_7875 e.c).symm ▸ o')
  have f := (AuxNs231.aux_decl_416 ⟨d, 1, c, aux_lem_3587 h.1, t⟩ m).2
  obtain ⟨E₂, o₂, q₂⟩ := t
  rw [aux_lem_7875] at o₂
  rw [aux_eq_lem_8533, Matrix.mul_one] at q₂
  have z : (p : ℂ) • (E₂ * aux_decl_38 e.δ) = aux_sym_3836 e (k' * (aux_sym_2935 p e.H e.μ _ * g)) * e.E₀ := by
    rw [q₂, Matrix.mul_assoc, ← Matrix.mul_smul, q, ← Matrix.mul_assoc, ← map_mul]
  refine ⟨E₂, _, o₂, z, .of_ne_zero fun n => ?_, _, by
    rw [← mul_assoc, (e.K.aux_sym_1573 _ _ e.pad.2 (Ideal.mem_span_singleton_self _)).aux_eq_lem_3176 f, mul_assoc]⟩
  obtain ⟨w, aux_sym_6643, aux_sym_3055⟩ := exists_vecMul_eq_zero_iff.2 ((e.v.V.subtype.map_det _).symm.trans ((congrArg _ n).trans (map_zero _)))
  have := congrArg (of (fun _ : Fin e.s.N => w) * · * aux_decl_38 e.δ⁻¹) z
  simp only [← Matrix.mul_assoc _ _ e.E₀, show of (fun _ => w) * aux_sym_3836 e _ = 0 from Matrix.ext fun _ => congrFun aux_sym_3055, Matrix.zero_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, aux_eq_lem_4216 hd, Matrix.mul_one, smul_eq_zero, Nat.cast_eq_zero, hd.1.ne', false_or] at this
  exact aux_sym_6643 (funext fun i => congrFun₂ (eq_of_complex_lem_511 o₂ (this.trans (Matrix.zero_mul _).symm)) i i)
theorem coprime_eq_of_complex_lem (aux_sym_1032 : auxDef_13518) (hd : aux_sym_10430 D D p e.δ) (fx : aux_sym_79 e.δ e.c = e.c) (h_step_41578 : e.a₀.aux_sym_7508 (e.σ'.comp e.x₀) e.c E')
    (q₀ : (p : ℂ) • (E' * aux_decl_38 e.δ) = aux_sym_3836 e e.G₀ * e.E₀) : aux_sym_10369 D e.δ ∧ ∀ a ∈ e.𝒜 3, ∀ x d α k, Nat.Coprime d p → aux_sym_10430 D D d α → auxDef_13345 a x α k →
      ∃ α' β, aux_sym_10430 D D d α' ∧ β * α = α' * e.δ ∧ aux_sym_10369 D β ∧ aux_sym_10149 a β x k (aux_sym_79 α e.c) := by
  obtain ⟨u, mk⟩ := (e.aux_sym_9828.fix _ (.inl e.aux_sym_484.1)).2
  refine (aux_sym_1032 D C p _ _ _ _ _ _ _ u Fact.out e.K.hp.2 e.aux_sym_9828 hd e.aux_sym_484.1 fx mk).imp_right fun t a m x d α k c h w => ?_
  obtain ⟨α', β, u', a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := t d α c h
  have r := det_lem_27 (AuxNs231.aux_decl_416 ⟨d, α, c, h, w⟩ m).1
  obtain ⟨E, o, q⟩ := w
  obtain ⟨F, o'⟩ := aux_exists_lem_59 m o a2
  have s := e.F.sg _ _ (.inl e.aux_sym_484.1) e.aux_sym_484.2 _ e.fld_190.1 a m d α α' _ _ _ _ _ _ _ _ _ _ _ h e.fld_190.2 o mk a2 a3 h_step_41578 o' q
  refine ⟨α', β, a1, aux_sym_6438, aux_sym_1912, aux_sym_6135, E, F, o, by rwa [← aux_lem_12298, aux_sym_6438, aux_lem_12298, fx], ?_⟩
  rw [← Matrix.mul_one E, ← mul_one (aux_decl_38 β), ← aux_eq_lem_4216 h, ← Matrix.mul_assoc E, q, ← Matrix.mul_assoc (aux_sym_3836 e _), ← Matrix.mul_assoc (aux_sym_3836 e _),
    ← map_mul, nonsing_inv_mul_cancel_right _ _ r, map_mul, Matrix.mul_assoc _ _ e.E₀, ← q₀, ← mul_assoc, ← aux_eq_lem_12289, aux_sym_6438, aux_eq_lem_12289,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc _ E',
    show aux_sym_3836 e (k.map e.σ') = (aux_sym_3836 e k).map e.σ from Matrix.ext fun _ _ => e.aux_sym_484.2 _]
theorem aux_lem_28265 {i f} (co : AuxStruct9 a i f) (o : a.aux_sym_7508 x y E) {h : MvPolynomial (Fin (C.r 3)) ℤ} (n : IsUnit (x (MvPolynomial.aeval f h))) :
    AuxNs6498.aux_sym_3254 e.v C (h.map (Int.castRingHom _)) y := ⟨i, (co _ _ _ o).1, by
  have : (e.v.V.subtype.comp x).comp (MvPolynomial.aeval f).toRingHom = (MvPolynomial.aeval (R := e.v.V)
      fun j => C.θ 3 y j / C.θ 3 y i).toRingHom.comp (MvPolynomial.map (Int.castRingHom _)) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun j => by simp [(co _ _ _ o).2]
  exact (congrArg _ (DFunLike.congr_fun this h)).symm.trans ((e.v.V.valuation_eq_one_iff _).1 n)⟩
theorem aux_lem_2365 {V : ValuationSubring ℂ} {κ : Type} {F G : MvPowerSeries κ ℂ} (h : aux_sym_4592 V F) (h' : aux_sym_4592 V G) : aux_sym_4592 V (F * G) := fun a => by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact sum_mem fun _ _ => mul_mem (h _) (h' _)
theorem aux_sym_8277 (aux_sym_770 : auxDef_7474) {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {ε : m.κ ≃ Fin (C.r 3)} {δ : T.G} (hδ : e.δ = o.mat δ) (is : Is o 1 C 3 m)
    (inj : ∀ x, (m.aux_sym_3628 e.v.V x → ∃ I τ, auxDef_1495 m e.v.V x I τ) ∧ ∀ I τ, auxDef_1495 m e.v.V x I τ → ∀ a : m.A e.v.V ⊤, aux_sym_4592 e.v.V (τ a.1))
    (aux_sym_2103 : ∀ x, AuxNs6498.auxDef_8790 e.v C (o.pr x) → ∃ t : ℂˣ, m.aux_sym_3628 e.v.V (t • x)) (aux_sym_1952 : aux_sym_6570.aux_sym_4122 e.v C o m δ)
    (aux_sym_2926 : ∀ y, m.aux_sym_3628 e.v.V y → ∃ s : ℂˣ, m.aux_sym_3628 e.v.V (s • δ • y)) (aux_sym_9440 : a ∈ e.𝒜 3) {i f} (co : AuxStruct9 a i f)
    (exp : ∀ x y E I τ, a.aux_sym_7508 x (o.pr y) E → auxDef_1495 m e.v.V y I τ → ∃ Θ : a.R →+* AuxNs64.AuxNs30 T ℂ, (∀ r, aux_sym_4592 e.v.V (Θ r) ∧
      MvPowerSeries.constantCoeff (Θ r) = x r) ∧ ∀ j l, Θ (f j) * τ (m.z (ε.symm l)) = Θ (f l) * τ (m.z (ε.symm j)))
    {B : Type} [CommRing B] {ι : a.R →+* B} {aux_sym_7508 g} (aux_sym_1771 : AuxNs6498.ringHomComplexDef_18 a ι aux_sym_7508 g o m ε.symm f) : aux_sym_3981 a ι aux_sym_7508 g i f :=
    fun s φ x y E γ c s1 l n s2 h q => by
  have X := (aux_lem_8419 h).choose_spec.1
  obtain ⟨y, rfl, pt⟩ : ∃ z, o.pr z = y ∧ m.aux_sym_3628 e.v.V z := by
    obtain ⟨z, rfl⟩ := o.im.1.ge X
    exact (aux_sym_2103 z (aux_lem_8419 h)).elim fun t u => ⟨_, ((o.im.2 _ _).2 ⟨t, rfl⟩).symm, u⟩
  obtain ⟨I, τ, aux_sym_2728⟩ := (inj y).1 pt
  obtain ⟨Θ, t1, t2⟩ := exp x y E I τ h aux_sym_2728
  obtain ⟨g', hg⟩ := (o.inj.2 _).2 ⟨1, aux_lem_11085 c⟩
  have aux_sym_9945 : g'⁻¹ ∈ m.Γ := inv_mem ((is.aux_sym_5807 g').2 ⟨γ, c, (one_mul _).trans (hg.trans (mul_one _).symm)⟩)
  have aux_sym_8275 : ∀ j, T.ρ g'⁻¹ (m.z j) = m.z j := fun j => (m.full _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ aux_sym_9945
  have ev : ∀ (g : T.G) y f, T.ev (g • y) f = T.ev y (T.ρ g⁻¹ f) := fun g y f => by
    rw [← T.aux_sym_2867 g (T.ρ g⁻¹ f), ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
  have aux_sym_2417 : ∀ c, T.ρ g'⁻¹ (m.aux_sym_176 c) = m.aux_sym_176 c := fun c => by simp only [aux_sym_6157.aux_sym_6412.aux_sym_176, Finsupp.prod, map_prod, map_pow, aux_sym_8275]
  have aux_sym_2431 : m.aux_sym_3628 e.v.V (g' • y) := by simpa only [aux_sym_6157.aux_sym_6412.aux_sym_3628, ev, aux_sym_8275, aux_sym_2417] using pt
  have f1 : f i = 1 := (den aux_sym_9440).eq e.pad.1 aux_sym_10535 aux_decl_77 fun x ⟨_, _, _, _, _, _, u, _⟩ => Subtype.ext (((co _ _ _ u).2 i).trans
    ((div_self (co _ _ _ u).1.2.1).trans (by simp)))
  have s1' : ∀ r, s (ι r) = r := DFunLike.congr_fun s1
  have k := aux_sym_1771 _ y (δ * g') I τ (Θ.comp s) (by rwa [map_mul, hg, ← hδ]) aux_sym_2728 (fun r => (t1 _).2) (by
    simpa only [RingHom.comp_apply, s1'] using t2) i
  have aux_sym_5336 : ∀ j, τ (T.ρ (δ * g')⁻¹ (m.z j)) = Θ (φ (f (ε j))) * τ (T.ρ (δ * g')⁻¹ (m.z (ε.symm i))) := fun j =>
    mul_left_cancel₀ (a := Θ (s (g i))) (fun z => n (Subtype.ext ((t1 _).2.symm.trans (z ▸ map_zero _)))) (by
      simpa only [RingHom.comp_apply, ε.symm_apply_apply, ← mul_assoc, ← map_mul, ← s2] using k (ε j))
  have aux_sym_5555 : ∀ j, τ (m.z j) = Θ (f (ε j)) * τ (m.z (ε.symm i)) := fun j => by simpa [f1] using t2 i (ε j)
  have un : ∀ (g : T.G) {F : m.κ → _} {w}, (∀ j, τ (T.ρ g⁻¹ (m.z j)) = F j * w) → IsUnit w := fun g F w r => by
    obtain ⟨J, u, -⟩ := m.aux_sym_8220 (g • y)
    rw [map_mul, ev, ← aux_sym_2728.2.2.1, r, map_mul] at u
    exact MvPowerSeries.isUnit_iff_constantCoeff.2 (right_ne_zero_of_mul (left_ne_zero_of_mul u)).isUnit
  obtain ⟨w, hw⟩ := un _ aux_sym_5336
  obtain ⟨t, ht⟩ := aux_sym_2926 _ aux_sym_2431
  rw [hδ]
  refine aux_sym_770 D C p _ _ _ X γ c ?_
  rw [← aux_eq_lem_2869, ← hg, ← o.eqv]
  refine aux_sym_1952.aux_sym_10684 1 (T.ρ δ⁻¹) _ I (τ.comp (T.ρ g'⁻¹)) (fun x f => by rw [one_smul, ev]) ⟨aux_sym_2431, ?_, fun f => (aux_sym_2728.2.2.1 _).trans (ev _ _ _).symm,
    fun b => by rw [ev, aux_sym_8275]; exact (congrArg τ (aux_sym_8275 _)).trans (aux_sym_2728.2.2.2 b)⟩ ⟨τ (m.z (ε.symm i)) ^ p * w⁻¹.1, t,
    ((un 1 (by simpa using aux_sym_5555)).pow p).mul w⁻¹.isUnit, ht, fun j a => ?_⟩
  · simpa only [AuxNs64.aux_sym_260, ev, map_mul, aux_sym_8275, aux_sym_2417, m.aux_sym_4195 I _ aux_sym_9945] using aux_sym_2728.2.1
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (l (f (ε j)))
  have : τ (m.z (ε.symm i)) ^ p * w⁻¹.1 * τ (T.ρ g'⁻¹ (T.ρ δ⁻¹ (m.z j))) - τ (T.ρ g'⁻¹ (m.z j)) ^ p =
      MvPowerSeries.C (p : ℂ) * (τ (m.z (ε.symm i) ^ p) * Θ r) := by
    rw [← AlgEquiv.mul_apply, ← map_mul T.ρ, ← _root_.mul_inv_rev, aux_sym_5336, ← hw, aux_sym_8275, aux_sym_5555 j, eq_add_of_sub_eq hr, map_add, map_mul, map_pow, map_pow,
      map_natCast, map_natCast]
    linear_combination τ (m.z (ε.symm i)) ^ p * (p * Θ r + Θ (f (ε j)) ^ p) * w.inv_mul
  refine (congrArg (fun F => e.v.V.valuation (MvPowerSeries.coeff a F)) this).trans_lt ?_
  rw [MvPowerSeries.coeff_C_mul, map_mul]
  exact (mul_le_of_le_one_right' ((e.v.V.valuation_le_one_iff _).2 (aux_lem_2365 ((inj y).2 I τ aux_sym_2728
    ⟨_, pow_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) p⟩) (t1 r).1 a))).trans_lt e.v.lt

theorem aux_lem_11362 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_2804 : aux_sym_6522.idealRingHomPrimeDef_3) (sec : aux_sym_6522.auxDef_4329) (inj : AuxNs64.auxDef_3965) (aux_sym_5912 : detIdealLocalRingDef) (aux_sym_10809 : detIdealSubringDef) (aux_sym_5853 : auxDef_12047)
    (aux_sym_770 : auxDef_7474) (aux_sym_1032 : auxDef_13518) (aux_sym_10011 : auxDef_10340) (ind : auxDef_3543) (aux_sym_2103 : aux_sym_4729.M.complexDef_243 ℱ S) (aux_sym_5846 : aux_sym_4729.M.auxDef_12031 ℱ) : aux_sym_4729.M.auxDef_5472 (aux_sym_4729.aux_sym_8270 ℱ) S := by
  intro D 𝔱 T o m x R aux_sym_490 z₀ _ ε _ s l H μ N K 𝒢 sh aux_sym_10448 p hp n₀ v r m₀ δ g 𝒜 F
  have b := aux_sym_490.2.1
  have is := z₀.is
  let h_step_37364 : AuxStruct242 := ⟨s, l, H, μ, sh.2.1, sh.1.symm, sh.2.2⟩
  obtain ⟨d, δ₀, dl, h₀, f₀, aux_sym_5846⟩ := aux_sym_5846 D _ 𝔱 R aux_sym_490
  replace aux_sym_2103 := (aux_sym_2103 D _ 3 T o m R z₀).2
  rw [sh.1] at aux_sym_10448
  obtain ⟨c, cl, -, inc⟩ := aux_lem_26613 aux_sym_10862 _ _ H sh.2.1 R aux_sym_490.1.1 aux_sym_10448
  have k := aux_decl_203 aux_sym_6522.aux_decl_309 aux_sym_6522.aux_sym_121 aux_sym_6522.aux_sym_7426
  have mor := aux_sym_6522.aux_lem_24708
  have can := aux_sym_6522.aux_decl_336
  have ext := aux_sym_6522.aux_lem_14575
  have n : (¬ p ∣ d ∧ ℱ R < p) ∧ c + aux_sym_2926 k h_step_37364 + aux_sym_2926 aux_sym_6522.aux_sym_304 h_step_37364 + aux_sym_2926 mor h_step_37364 + aux_sym_2926 can h_step_37364 + aux_sym_2926 ext h_step_37364 < p := by
    have := aux_sym_10862.aux_sym_78 aux_sym_490.1.1
    have := aux_sym_10862.mul (ℱ R) (a := 99) (c := ℱ R)
    have := (aux_sym_4729.aux_sym_5566.aux_le_lem_104 sh.2.1 aux_sym_10448 (aux_sym_4729.aux_sym_5566.aux_le_lem_8616 aux_sym_490.1.1)).trans (aux_sym_4729.aux_sym_5566.aux_le_lem_3396 aux_sym_10862 aux_sym_490.1.1)
    have : aux_sym_2926 k h_step_37364 ≤ _ := aux_lem_24813 _ (aux_lem_16335 _ _ H sh.2.1)
    have : aux_sym_2926 aux_sym_6522.aux_sym_304 h_step_37364 ≤ _ := aux_lem_24813 _ (aux_sym_6522.aux_lem_4331 _ _ H sh.2.1)
    have : aux_sym_2926 mor h_step_37364 ≤ _ := aux_lem_24813 _ (aux_sym_6522.aux_lem_16435 _ _ H sh.2.1)
    have : aux_sym_2926 can h_step_37364 ≤ _ := aux_lem_24813 _ (aux_sym_6522.aux_lem_32655 _ _ H sh.2.1)
    have : aux_sym_2926 ext h_step_37364 ≤ _ := aux_lem_24813 _ (aux_sym_6522.aux_lem_20896 _ _ H sh.2.1)
    beta_reduce at cl
    exact ⟨⟨Nat.not_dvd_of_pos_of_lt h₀.1 (by omega), by omega⟩, by omega⟩
  obtain ⟨u, -, aux_sym_3482⟩ := g.aux_sym_8218.2
  have aux_sym_484 : v.auxDef_8896 u.σ := fun a h => by
    have := (u.fr a).2 ((aux_sym_3482 a).1 h)
    by_cases z : u.σ a - a ^ p = 0
    · simp [z]
    rwa [← not_le, ← inv_le_one₀ (u.ν.pos z), ← map_inv₀, ← aux_sym_3482, ← ValuationSubring.valuation_le_one_iff, map_inv₀,
      inv_le_one₀ ((Valuation.pos_iff _).2 z), not_le] at this
  obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := g.aux_sym_9828.aux_sym_6874.2
  obtain ⟨a₀, m₀', x₀, E₀, h_step_41578⟩ := F.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
  let e : _ → AuxStruct23 (S.C D) p := fun G => ⟨h_step_37364, v, _, 𝔱, _, r, _, N, K, 𝒢, 𝒜, F.toAuxStruct38, g.aux_sym_1175.1, g.aux_sym_9828.toAuxStruct11,
    ⟨.of_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero), g.aux_sym_8218.1⟩, u.σ, (u.σ.toRingHom.comp v.V.subtype).codRestrict v.V fun a =>
      (aux_sym_3482 _).2 ((u.fr _).1.trans_le ((aux_sym_3482 _).1 a.2)), ⟨aux_sym_484, fun _ => rfl⟩, a₀, x₀, E₀, ⟨m₀', h_step_41578⟩, G, use k (by omega), aux_sym_2804, mor, can,
    by omega, by omega, by omega⟩
  have st := fun β h => (g.aux_sym_1952.aux_sym_472 β h).imp_left (pow_one p ▸ · : _ → aux_sym_10430 D D p β)
  have hd := (st _ ⟨1, one_mem _, 1, one_mem _, by rw [show aux_sym_3395 _ = _ from aux_eq_lem_11171, one_mul, mul_one]⟩).1
  obtain ⟨fx, aux_sym_5846⟩ := aux_sym_5846 p v _ _ hp.out n.1.1 g.aux_sym_9828.aux_sym_7902
  obtain ⟨E', G, o', q, h_step_20628⟩ := det_complex_eq_of_coprime_lem (e := e 0) (hp.out.coprime_iff_not_dvd.2 n.1.1).symm h₀ f₀ hd fun k w =>
    aux_eq_lem_6482 (e := e 0) v.V ▸ aux_sym_5846 s E₀ k (a₀.fr _ _ _ h_step_41578).2.1 w
  obtain ⟨aux_sym_5955, aux_sym_6407⟩ := coprime_eq_of_complex_lem (e := e G) aux_sym_1032 hd fx o' q
  obtain ⟨j, h, h1, h2, h3⟩ := g.aux_sym_1952.one
  obtain ⟨j', h', h4, h5, aux_sym_10106⟩ := aux_sym_10011 D _ p v r _ _ _ g.aux_sym_8218.2 aux_sym_484 (g.aux_sym_9828.fix _ (.inl aux_sym_484)).1 g.aux_sym_9828.dense.1 j h h1 h2
  obtain ⟨κ, cr⟩ := F.ring_hom_fld_7
  refine ⟨_, aux_decl_111 (e := e G) ⟨⟨ext, (by omega : aux_sym_2926 ext h_step_37364 < p)⟩, sec, aux_sym_5912, aux_sym_10809, aux_sym_6407, h_step_20628, fun a aux_sym_9440 i f co => ⟨_, F.aux_sym_4418 a aux_sym_9440 i f co j' h' h4 h5, fun x y E w z =>
    (h3 y (aux_sym_10106 y (aux_lem_28265 (e := e G) co w z))).imp fun _ t => ⟨t.1, t.2.2⟩⟩, fun β w => ⟨(st β w).1, (st β w).2.1, ?_⟩⟩ (fun a aux_sym_9440 => ?_)
    aux_sym_5853 aux_sym_5955 ind fun R k k' _ _ _ _ x x' g t => inc ⊤ R k k' x x' g ?_⟩
  · obtain ⟨γ, g1, γ', g2, rfl⟩ := w
    exact ⟨1, _, _, Nat.coprime_one_left p, aux_lem_33225 (aux_lem_11085 g1), aux_lem_11085 g2, by
      rw [mul_assoc, mul_assoc, show aux_sym_3395 γ.1 * (aux_sym_5088 γ)⁻¹ = 1 from aux_eq_lem_8832 (aux_lem_11085 g1), mul_one]; rfl⟩
  · obtain ⟨i, f, co, -⟩ := F.fn 3 a aux_sym_9440
    obtain ⟨B, _, ι, aux_sym_7508, ε', g', c1, c2, aux_sym_10146⟩ := cr 3 1 _ g.aux_sym_1952.aux_sym_472 a aux_sym_9440 i f co
    exact ⟨i, f, B, _, ι, aux_sym_7508, g', κ, ε', co, c1, aux_sym_10146 a aux_sym_9440 i f co, aux_sym_8277 (e := e G) aux_sym_770 rfl is (fun x => (inj T m _ p g.aux_sym_1171.aux_sym_1573 x).imp_right
      fun t I τ c a => (t I τ c a).1) (fun x => ((aux_sym_2103 p hp.out n.1.2 v.V v.lt v.lt).2.1 x).1) g.aux_sym_1952 (g.aux_sym_1171.aux_sym_2926 δ) aux_sym_9440 co (F.exp a aux_sym_9440 i f co) c2⟩
  · have := t.2
    exact aux_sym_6522.aux_lem_18091 (Ideal.mem_span_singleton_self _) (hp.out.coprime_factorial_of_lt (by omega)).symm

end aux_sym_6671.AuxNs2628.N

