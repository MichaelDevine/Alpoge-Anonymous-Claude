import Proofs.MvPolynomial.MvpolyMatrixDet203
import Proofs.MvPolynomial.MvpolyMatrixComplex96
import Proofs.MvPolynomial.MvpolyPolyMatrixEq85

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs1258
open aux_sym_6671 aux_sym_4729.K Matrix MvPolynomial Filter Topology
open aux_sym_9078 (aux_sym_5591)
open aux_sym_2962 (aux_sym_8668 AuxStruct76 AuxStruct50 complexDef_94)
open aux_sym_2962.MvpolyMatrixNs20 (aux_lem_11087 of_complex_lem_678 aux_lem_12434)
open aux_sym_2962.K (aux_eq_lem_1690 aux_eq_lem_12420 aux_lem_31686 aux_lem_963 aux_lem_27576)
variable {D : AuxStruct54} {K : AuxStruct76 D} {c : aux_sym_8668 D} {F : ℕ → ℕ} {k a r s w d M R B Z : ℕ} {u u' θ : aux_sym_3583 D.n ℝ → Fin r → ℂ} {β β' : aux_sym_5046 D.n ℚ}

theorem aux_sym_638 (p : 0 < a) (t : ℂ) : ∀ᶠ z in 𝓝 t, z ^ a = t ^ a → z = t := by
  have f : ({z | z ^ a = t ^ a} \ {t}).Finite :=
    (Polynomial.nthRoots a (t ^ a)).finite_toSet.subset fun z h => (Polynomial.mem_nthRoots p).2 h.1
  filter_upwards [f.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl] with z h e
  exact by_contra fun n => h ⟨e, n⟩
theorem aux_sym_8261 (p : 0 < a) (x : Fin r → ℂ) : ‖x‖ ^ a ≤ ‖fun I : Fin a → Fin r => ∏ l, x (I l)‖ := by
  cases isEmpty_or_nonempty (Fin r)
  · rw [Subsingleton.elim x 0, norm_zero, zero_pow p.ne']; exact norm_nonneg _
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖x i‖
  refine (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) a).trans
    (le_of_eq_of_le ?_ (norm_le_pi_norm _ fun _ => i))
  simp
theorem aux_lem_19261 (z : 2 ≤ Z) : aux_sym_1701 Z Complex.I :=
  ⟨.X ^ 2 + .C 1, (Polynomial.monic_X_pow_add_C _ two_ne_zero).ne_zero, Polynomial.natDegree_X_pow_add_C.trans_le z, fun i => by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]; split_ifs <;> omega, by simp⟩
theorem prod_of_complex_lem_13 (z : aux_sym_6058 Z) (l : a ≤ Z) {x : Fin r → ℂ} (h : aux_sym_1633 Z x) : aux_sym_1633 (A 1 Z) fun I : Fin a → Fin r => ∏ l, x (I l) := by
  obtain ⟨n, t, t0, h⟩ := h
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  refine ⟨fun e => Finset.prod_ne_zero_iff.2 (fun _ _ => n) (congrFun e fun _ => i), t ^ a, pow_ne_zero _ t0, fun I => ?_⟩
  have := AuxNs924.prod_lem_103 (s := Finset.univ) (f := fun l => t * x (I l)) (by simpa using l) fun l _ => h _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact aux_lem_7231 this (AuxNs924.aux_le_lem_5047 z)
theorem aux_lem_29780 {x : Fin r → ℂ} {σ : ℂ ≃+* ℂ} (f : aux_sym_4831 Z σ) (h : aux_sym_1633 Z x) : aux_sym_5591 (σ ∘ x) x :=
  let ⟨t, t0, h⟩ := h.2
  ⟨σ t / t, div_ne_zero ((map_ne_zero σ).2 t0) t0, funext fun i => show x i = σ t / t * σ (x i) by
    rw [div_mul_eq_mul_div, ← map_mul, f _ (h i), mul_div_cancel_left₀ _ t0]⟩
theorem aux_sym_6682 {σ : ℂ ≃+* ℂ} (z : aux_sym_6058 Z) (l : r ≤ Z) (f : aux_sym_4831 Z σ) (h : aux_sym_7604 Z fun p => ∃ y ∈ D.X, aux_sym_5591 (u y) p) : ringHomComplexDef_48 σ u := fun y m =>
  have e := fun τ f => (AuxNs366.aux_sym_7063 _ Z _ z ((Fintype.card_fin r).trans_le l) h).2.2 τ f _ ⟨y, m, 1, one_ne_zero, (one_smul _ _).symm⟩
  ⟨(e σ f).imp fun x ⟨a, t, t0, b⟩ => ⟨a, t⁻¹, inv_ne_zero t0, by rw [b, inv_smul_smul₀ t0]⟩,
    (e σ.symm fun v a => σ.symm_apply_eq.2 (f v a).symm).imp fun x ⟨a, t, t0, b⟩ => ⟨a, σ t, (map_ne_zero σ).2 t0,
      funext fun i => (σ.symm_apply_eq.1 (congrFun b i)).trans (map_mul σ _ _)⟩⟩
theorem den (h : AuxNs4330 Z β) (i j) : (β i j).den ∣ Z.factorial :=
  Nat.dvd_factorial (β i j).den_pos ((AuxNs366.aux_sym_1298 Z _ (AuxNs6209.aux_sym_2284 (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1
theorem aux_lem_10282 (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_6849 : aux_sym_6671.F.aux_sym_11004) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) {y} (z : aux_sym_6058 Z) (n : D.n ≤ Z) (h : D.AuxNs199 D β) (q : AuxNs4330 Z β) (c : aux_sym_1951 D Z y) :
    aux_sym_1951 D (A 1 Z) (aux_sym_4062 β *ᵥ y) := by
  obtain ⟨-, -, a, b, -⟩ := aux_sym_6849 D D _ _ y h (L.aux_lem_4423 (aux_sym_10256 D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩).2.2.2.2.1)
  exact ⟨((aux_sym_1033 D).2.1 _ (h.2.2.2 y c.1.1)).2 ((congrArg (D.aux_sym_5355 · _) b).trans (a.trans (((aux_sym_1033 D).2.1 y c.1.1).1 c.1))),
    AuxNs2714.aux_sym_192 z n (fun x => AuxNs6209.aux_sym_2284 (Rat.castHom ℝ) (q x.1 x.2.1)) c.2⟩
theorem aux_lem_2656 (m : 3 ∣ M) (b : AuxStruct50 M k θ) : aux_sym_9049 D k θ := ⟨b.2.1, fun j f h =>
  let ⟨_, p, e⟩ := b.2.2.2.2 j f (aux_sym_7188.K.aux_lem_14267 h m)
  (AuxNs2714.hb p).imp fun _ h y hy => (congrArg _ (e y hy)).trans_le (h _)⟩
theorem aux_lem_1504 (p : 0 < a) (h : aux_sym_9049 D k u) : aux_sym_9049 D (k * a * 1) (aux_sym_7313 D a u) := ⟨mul_pos (mul_pos h.1 p) one_pos, fun j f m => by
  rw [mul_one, mul_assoc] at m
  obtain ⟨C, e⟩ := h.2 _ f m
  refine ⟨|C|, fun y hy => (e y hy).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (aux_sym_8261 p _) j⟩
theorem complex_eq_lem_308 (y) : complexDef_94 D β k θ y = fun i => (D.aux_sym_9256 ((aux_sym_4062 β).map Complex.ofReal) y ^ k)⁻¹ * θ (aux_sym_4062 β *ᵥ y) i :=
  funext fun _ => div_eq_inv_mul _ _
theorem aux_sym_5955 (g : AuxStruct114 F) (t : complexCardDef_9 F^[3]) (q : aux_sym_2117 F D R) (b : R ≤ B) (l : AuxNs34 M B) {η : aux_sym_3583 D.n ℝ → Fin s → ℂ} (e : w = k * a)
    (z : w + s + 1 + r ^ a ≤ B) (bs : AuxStruct50 M w η) (v : Val F D B η) (aux_sym_4243 : ∀ i, D.AuxStruct153 M k (u · i)) (aux_sym_3558 : aux_sym_9049 D k u) (v' : Val F^[2] D B u) :
    aux_sym_3715 D (aux_sym_1701 (F^[27] B)) 1 η (aux_sym_7313 D a u) := by
  subst e
  have f : F ≤ F^[3] := aux_lem_14776 g (j := 1) (by omega)
  refine (t D R (q.mono f le_rfl) B b M _ _ η 1 _ _ l (by simpa using z) (aux_sym_10954 bs) (v.mono f le_rfl) (fun I => ?_)
    (aux_lem_1504 (Nat.pos_of_mul_pos_left bs.2.1) aux_sym_3558) fun B' b' y c => ?_).mono fun x h =>
      aux_lem_7231 h (congrFun (Function.iterate_mul F 3 9) B).ge
  · have := aux_sym_7188.K.of_complex_lem_914 Finset.univ (F := fun l y => u y (I l)) (a := fun _ => k) fun l _ => aux_sym_4243 _
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm, ← mul_one (k * a)] at this
  have o : B ≤ F^[2] B' := le_trans b' (aux_lem_14776 g (j := 0) (by omega) B')
  exact (prod_of_complex_lem_13 (le_trans q.sd.1 (b.trans o)) (le_trans ((Nat.le_mul_of_pos_left a aux_sym_3558.1).trans (by omega)) o) (v' B' b' y c)).mono
    ((AuxNs2714.AuxNs76 g le_rfl).trans_eq (Function.iterate_succ_apply' F 2 B').symm)

section
variable (cn : aux_sym_10665.auxDef_10560) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (K) (h : D.AuxNs199 D β) (h' : D.AuxNs199 D β') (i : β * β' = 1) (a₁ : ∀ i j, (β i j).den ∣ d)
  (a₂ : ∀ i j, (β' i j).den ∣ d)
include cn hc ce K h h' i a₁ a₂
open aux_sym_6671.L aux_sym_6671.aux_sym_2902.AuxStruct26 in
theorem aux_lem_2952 {f} (m : D.AuxStruct153 M k f) : D.AuxStruct153 (M * (d * d)) k (aux_sym_2962.aux_sym_120 D (aux_sym_4062 β) k f) := by
  refine ⟨aux_sym_2962.K.aux_mem_lem_2018 cn hc ce K.toAuxStruct68 (aux_lem_963 h) m.1, fun γ g y hy => ?_⟩
  obtain ⟨δ, g', e⟩ := AuxNs1202.aux_sym_4629 h.2.2.1 ((Set.image_subset_iff.2 h.2.2.2).antisymm fun y m => ⟨_, h'.2.2.2 y m,
    show aux_sym_4062 β *ᵥ aux_sym_4062 β' *ᵥ y = y by rw [mulVec_mulVec, ← aux_eq_lem_15563, i, aux_eq_lem_4667, one_mulVec]⟩) i (mul_eq_one_comm.1 i) a₁ a₂ g
  have : aux_sym_10665.aux_sym_120 D γ k (aux_sym_2962.aux_sym_120 D (aux_sym_4062 β) k f) y = aux_sym_2962.aux_sym_120 D (aux_sym_4062 β) k f y := by
    rw [aux_eq_lem_1690, aux_eq_lem_12420 cn _ (aux_lem_27576 cn g) hy, ← e, ← aux_eq_lem_12420 cn _ (aux_lem_963 h) hy, ← aux_eq_lem_1690]
    exact congrArg (· / _) (aux_lem_12434 cn m g' (h.2.2.2 y hy))
  exact ((div_eq_iff (pow_ne_zero k (aux_sym_10665.P.aux_sym_8275 cn (aux_sym_298.aux_sym_9507.aux_lem_7335 g) hy).1)).1 this).trans (mul_comm _ _)
open aux_sym_6671.L aux_sym_6671.aux_sym_2902.AuxStruct26 in
theorem aux_lem_9767 (lv : aux_sym_6671.F.aux_sym_3085) (dg : complexNormDef_24) (p : 0 < d) (m : aux_sym_9049 D k θ) : aux_sym_9049 D k (complexDef_94 D β k θ) := ⟨m.1, fun j f aux_sym_4243 => by
  have i' := mul_eq_one_comm.1 i
  refine ((dg D k _ θ m).2 _ _ j _ (aux_sym_10278.J.aux_sym_5190 lv (by positivity)) (aux_sym_10278.J.aux_lem_6526 (aux_lem_2952 K cn hc ce h' h i' a₂ a₁ aux_sym_4243))).imp fun C e y hy => ?_
  have e₁ : f y = aux_sym_2962.aux_sym_120 D (aux_sym_4062 β) (k * j) (aux_sym_2962.aux_sym_120 D (aux_sym_4062 β') (k * j) f) y := by
    rw [aux_eq_lem_12420 cn _ (aux_lem_963 h) hy, ← aux_eq_lem_15563, i', aux_eq_lem_4667, aux_lem_31686 cn hy]
  refine le_of_eq_of_le (congrArg _ (e₁.trans (div_eq_inv_mul _ _))) ?_
  rw [show complexDef_94 D β k θ y = (D.aux_sym_9256 ((aux_sym_4062 β).map Complex.ofReal) y ^ k)⁻¹ • θ (aux_sym_4062 β *ᵥ y) from complex_eq_lem_308 y, norm_smul, mul_pow, norm_mul, pow_mul, ← inv_pow, norm_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (e _ (h.2.2.2 y hy)) (by positivity)⟩
end

variable (aux_sym_7353 : aux_sym_2962.mvpolyTraceRingHomDef)
include aux_sym_7353
theorem aux_sym_6516 {t : ℂ} (h : K.aux_sym_733 c k u (t • u)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous 1) (f : P.map (c.σ : ℂ →+* ℂ) = P) :
    K.J c k (fun y => eval (u y) P) (t • fun y => eval (u y) P) := by
  have := (aux_sym_7353 D K c).2.2.2.2.1 _ _ _ _ _ P h p
  rw [mul_one, f] at this
  exact aux_lem_11087 aux_sym_7353 this (fun _ _ => rfl) fun x _ => (AuxNs2714.hom p t (u x)).trans (by rw [pow_one]; rfl)
theorem aux_sym_196 (it : aux_sym_2962.auxDef_4442) {τ : ℂ} (p : 0 < a) (t0 : τ ≠ 0) (h : K.aux_sym_733 c k u u') (n : u c.y' ≠ 0) (ho : ∀ i, D.aux_sym_8435 (u · i))
    (v : K.aux_sym_733 c (k * a) (aux_sym_7313 D a u) (τ • aux_sym_7313 D a u)) : ∃ t : ℂ, t ≠ 0 ∧ K.aux_sym_733 c k u (t • u) := by
  obtain ⟨o, n⟩ := Function.ne_iff.1 n
  have m := c.ok.2.1
  have J := (aux_sym_7353 D K c).2.2.2.1
  have e : ∀ I, ∀ᶠ x in 𝓝[D.X] c.y', aux_sym_7313 D a u' x I = τ * aux_sym_7313 D a u x I := fun I => by
    have := (aux_sym_7353 D K c).2.2.2.2.1 _ k a u u' (∏ l, X (I l)) h (by
      simpa using IsHomogeneous.prod Finset.univ (fun l => X (I l)) (fun _ => 1) fun l _ => isHomogeneous_X ℂ _)
    simp only [map_prod, map_X, eval_X] at this
    exact ((J _ _ _ this).2.2.2.1 _).1 (v I)
  have aux_sym_1945 := ((it D _).2.1 _ m ((it D _).1.1 (ho o) _ m)).1
  have nz := Tendsto.eventually_ne aux_sym_1945 n
  have e0 : ∀ᶠ x in 𝓝[D.X] c.y', (u' x o / u x o) ^ a = τ := (e fun _ => o).mp (nz.mono fun x z w => by
    simp only [aux_sym_7313, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at w
    rw [div_pow, w, mul_div_cancel_right₀ _ (pow_ne_zero _ z)])
  have e1 := e0.self_of_nhdsWithin m
  have q : ∀ᶠ x in 𝓝[D.X] c.y', (u' x o / u x o) ^ a = (u' c.y' o / u c.y' o) ^ a → u' x o / u x o = u' c.y' o / u c.y' o :=
    Tendsto.eventually (((it D _).2.1 _ m (J _ _ _ (h o)).2.1).1.div aux_sym_1945 n) (aux_sym_638 p _)
  generalize u' c.y' o / u c.y' o = t at e1 q
  have t1 : t ≠ 0 := fun z => t0 (by rw [← e1, z, zero_pow p.ne'])
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one.2 p
  refine ⟨t, t1, fun i => ((J _ _ _ (h i)).2.2.2.1 _).2 ?_⟩
  filter_upwards [e (Fin.cons i fun _ => o), e0, nz, q] with x w aux_sym_6643 z q
  simp only [aux_sym_7313, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    (div_eq_iff z).1 (q (aux_sym_6643.trans e1.symm))] at w
  exact mul_right_cancel₀ (pow_ne_zero b (mul_ne_zero t1 z)) (w.trans (by rw [← e1]; show _ = t * u x i * _; ring))

theorem aux_lem_29051 (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_6849 : aux_sym_6671.F.aux_sym_11004) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) (cn : aux_sym_10665.auxDef_10560) (aux_sym_6198 : aux_sym_10665.subalgebraComplexDef_3) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224)
    (aux_sym_9982 : AuxStruct23.auxDef_13616) (aux_sym_2 : aux_sym_2962.aux_sym_6966) (el : aux_sym_2962.nhdsNormExpDef) (it : aux_sym_2962.auxDef_4442) (aux_sym_3724 : aux_sym_2962.auxDef_11151) (pf : aux_sym_2962.aux_sym_7729) (one : auxDef_1048) (dg : complexNormDef_24) (aux_sym_2316 : AuxNs3181 (A 20))
    (g : AuxStruct114 F) (aux_sym_1530 : complexCardDef_9 F^[3]) (ac : auxDef_8036 F) (co : auxDef_10560 F) : auxDef_5290 F := fun D R Q H K Y aux_sym_10448 B hB N L σ f => by
  obtain ⟨s, e, aux_sym_6786⟩ : ∃ s : Sc, (∀ j, s.aux_sym_326 j = F^[j] B) ∧ ∀ i j, F^[i] (s.aux_sym_326 j) = s.aux_sym_326 (i + j) :=
    ⟨aux_sym_6872 g (le_trans Q.sd.1 hB), fun _ => rfl, fun i j => (Function.iterate_add_apply F i j B).symm⟩
  replace f : ∀ j ≤ 99 * 99, aux_sym_4831 (s.aux_sym_326 j) σ := fun j l z h =>
    f z (aux_lem_7231 h ((s.up l).trans_eq ((e _).trans (congrFun (Function.iterate_mul F 99 99) B))))
  have b : ∀ j, B ≤ s.aux_sym_326 j := fun j => (e 0).ge.trans s.up
  have b' : ∀ j, R ≤ s.aux_sym_326 j := fun j => le_trans hB (b j)
  have f2 : F ≤ F^[2] := aux_lem_14776 g (j := 1) (by omega)
  obtain ⟨c, cm⟩ : ∃ c, aux_sym_1951 D (s.aux_sym_326 1) c := by_contra fun n => one_ne_zero (Q.aux_sym_4091 B hB (D.aux_sym_5807 3) 0 (Nat.zero_le _) (fun _ => 1)
    ⟨le_rfl, by simp, (Subgroup.relIndex_self _).trans_le (L.1.trans_le L.2.2)⟩ (aux_sym_10278.J.aux_iff_lem_1079.2 ⟨(aux_sym_10665.P.aux_sym_10006 D).one_mem, fun _ _ _ _ =>
      ((mul_one _).trans (pow_zero _)).symm⟩) (fun y h => (n ⟨y, h.mono (e 1).ge⟩).elim) _ aux_sym_10665.P.aux_sym_4150)
  obtain ⟨α, a1, a2, aux_sym_10648⟩ := aux_sym_2316 D _ c (aux_sym_9924 Q.sd (b' 1)) cm
  replace a1 := aux_sym_4876 a1 ((aux_sym_4136 g (n := 3) (by omega) _).trans_eq (aux_sym_6786 3 1))
  replace a2 := aux_sym_4876 a2 ((aux_sym_4136 g (n := 3) (by omega) _).trans_eq (aux_sym_6786 3 1))
  have h := aux_sym_10648.1.1
  have h' := ((el D).2.1 α aux_sym_10648.1).1.1
  have i : α * α⁻¹ = 1 := mul_nonsing_inv α (Ne.isUnit fun z => (aux_lem_963 h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det α).symm.trans ((congrArg _ z).trans (map_zero _))))
  have : aux_sym_2733 s N 0 := ⟨L.2.2.trans (b 0)⟩
  have L' : AuxNs34 (N * ((s.aux_sym_326 (3 + 1)).factorial * (s.aux_sym_326 (3 + 1)).factorial)) (s.aux_sym_326 7) :=
    ⟨mul_pos L.1 (by positivity), L.2.1.mul_right _, aux_sym_5 s _ _⟩
  obtain ⟨w, r, η, wd, sz, ⟨bs, -⟩, v⟩ := H _ (b' 7) _ _ L' (s.aux_sym_326 1).factorial_pos (aux_sym_5 s _ _)
  replace sz := sz.trans_eq (aux_sym_6786 1 7)
  have aux_sym_10818 : ∀ {k a t} {u : _ → Fin t → ℂ}, w = k * a → t ≤ F B → (∀ i, D.AuxStruct153 _ k (u · i)) → aux_sym_9049 D k u → Val F^[2] D (s.aux_sym_326 11) u →
      aux_sym_3715 D (fun z => σ z = z) 1 η (aux_sym_7313 D a u) := fun {k a t u} aux_sym_10896 l aux_sym_4243 aux_sym_3558 v' =>
    have : aux_sym_2733 s (w + r) 8 := ⟨sz⟩
    have : aux_sym_2733 s t 1 := ⟨l.trans (e 1).ge⟩
    have : aux_sym_2733 s a 8 := ⟨((Nat.le_mul_of_pos_left a aux_sym_3558.1).trans aux_sym_10896.ge).trans (le_of_add_le_left sz)⟩
    (aux_sym_5955 g aux_sym_1530 Q (b' 11) (aux_lem_32283 L' s.up) aux_sym_10896 (aux_sym_5 s _ _) bs (v.mono le_rfl s.up) aux_sym_4243 aux_sym_3558 v').mono fun z h =>
      f _ (by omega) z (aux_lem_7231 h (aux_sym_6786 27 11).le)
  have lm : ∀ M, 3 ∣ M → M ∣ N → AuxNs34 M B := fun M m n => ⟨Nat.pos_of_dvd_of_pos n L.1, m, (Nat.le_of_dvd L.1 n).trans L.2.2⟩
  have pm : ∀ M, 3 ∣ M → M ∣ N → ∃ a, w = Y.w M * a ∧ aux_sym_3715 D (fun z => σ z = z) 1 η (aux_sym_7313 D a (Y.η M)) := fun M m n =>
    have y := aux_sym_10448 B hB M (lm M m n)
    have z := (Y.bs M (lm M m n).1 m).2
    ((Nat.dvd_factorial z.2.1 ((le_of_add_le_left y.1).trans (e 1).ge)).trans wd).imp fun a aux_sym_10896 => ⟨aux_sym_10896, aux_sym_10818 aux_sym_10896 (le_of_add_le_right y.1)
      (fun i => aux_sym_7188.K.aux_lem_14267 (z.2.2.1 i) (n.mul_right _)) (aux_lem_2656 m z) (y.2.mono f2 (b 11))⟩
  have aux_sym_5404 := (Y.bs 3 three_pos dvd_rfl).2
  have h_step_28263 := aux_sym_10448 B hB 3 (lm 3 dvd_rfl L.2.1)
  obtain ⟨ε, aux_sym_1889, -⟩ := aux_sym_2 D
  obtain ⟨a, rfl, aux_sym_838⟩ := pm 3 dvd_rfl L.2.1
  have T := one D K _ _ _ aux_sym_5404 σ ε α _ a r η c cm.1.1 aux_sym_10648 aux_sym_1889 L'.1 L'.2.1 bs (f 0 (by omega) _ (aux_lem_19261 (le_trans (by decide) (s.aux_sym_8675 0))))
    (fun i => f 1 (by omega) _ (AuxNs6209.aux_sym_2284 Complex.ofRealHom (cm.2 (i, ()))))
    (aux_lem_29780 (f _ (by omega)) ((v _ le_rfl c (cm.mono s.up)).mono (aux_sym_6786 1 7).le))
    (aux_sym_6682 (s.aux_sym_8675 _) ((le_of_add_le_right sz).trans s.up) (f _ (by omega))
      (aux_lem_31347 (co D R Q _ (b' _) _ _ _ η (aux_lem_32283 L' s.up) sz bs (v.mono le_rfl s.up)) (aux_sym_6786 9 _).le)) aux_sym_838
    (aux_sym_10818 rfl (le_of_add_le_right h_step_28263.1) (fun j => aux_lem_2952 K cn hc ce h h' i (den a1) (den a2) (aux_sym_7188.K.aux_lem_14267 (aux_sym_5404.2.2.1 j) L.2.1))
      (aux_lem_9767 K cn hc ce h h' i (den a1) (den a2) lv dg (Nat.factorial_pos _) (aux_lem_2656 dvd_rfl aux_sym_5404)) fun B' o y c => by
        rw [complex_eq_lem_308]
        exact AuxNs2714.aux_sym_4819 (h_step_28263.2 _ (((b 11).trans o).trans (aux_sym_10656 g _)) _ ((aux_lem_10282 aux_sym_10256 aux_sym_6849 aux_sym_1033 (le_trans (s.aux_sym_8675 11) o)
          (Q.sd.2.1.1.trans ((b' 11).trans o)) h (aux_sym_4876 a1 (le_trans s.up o)) c).mono (AuxNs2714.AuxNs76 g le_rfl)))
          (inv_ne_zero (pow_ne_zero _ (aux_sym_2962.K.aux_sym_7843 cn (aux_lem_963 h) c.1.1).1)))
  suffices aux_sym_1573 : ∀ d : aux_sym_8668 D, d.σ = σ → _ → AuxStruct77 K Y N d from fun y m => (T y m).imp (.imp fun d u => ⟨u.1, u.2.1, aux_sym_1573 d u.1 u.2.2⟩)
    (.imp fun d u => ⟨u.1, u.2.1, aux_sym_1573 d u.1 u.2.2⟩)
  rintro d rfl ⟨aux_sym_725, t, t0, j⟩
  refine ⟨aux_sym_725, fun M m n => ?_⟩
  obtain ⟨a', aux_sym_10896, t₀, P, n0, hP⟩ := pm M m n
  obtain ⟨⟨j', aux_sym_7117⟩, z⟩ := Y.bs M (lm M m n).1 m
  have y := aux_sym_10448 B hB M (lm M m n)
  have rk : ∀ i, aux_sym_2962.aux_sym_9784 D (Y.w 3 * j') (Y.η M · i) := fun i => aux_sym_7117 ▸ (aux_sym_2962.MvpolyMatrixNs20.aux_sym_332 cn aux_sym_6198 aux_sym_9982 (lm M m n).1 (z.2.2.1 i) (one_mem _)).2
  choose u' hu using fun i => (aux_sym_3724 D K _ _ _ d.ok.1 ((pf D K _ _ _ aux_sym_5404 _ d.ok.1 j').1 _ (rk i))).1 d rfl
  rw [← aux_sym_7117] at hu
  rw [aux_sym_10896] at j
  refine (aux_sym_196 aux_sym_7353 it (a := a') (τ := d.σ t₀ * t / t₀) (u' := fun y i => u' i y) (Nat.pos_of_mul_pos_left (bs.2.1.trans_eq aux_sym_10896))
    (div_ne_zero (mul_ne_zero ((map_ne_zero _).2 n0) t0) n0) hu ((dg D _ _ _ (aux_lem_2656 m z)).1 _ d.ok.2.1) (fun i => (z.2.2.1 i).1.1)
    fun I => aux_lem_11087 aux_sym_7353 (of_complex_lem_678 aux_sym_7353 (aux_sym_6516 aux_sym_7353 j (hP I).1 (MvPolynomial.ext _ _ fun μ => (coeff_map _ _ _).trans ((hP I).2.1 μ))) t₀)
      (fun x m => ((hP I).2.2 x m).symm) fun x m => ?_).imp fun t' aux_sym_7167 => ⟨aux_sym_7167.1, fun γ hγ i => ?_⟩
  · show d.σ t₀ * (t * eval (η x) (P I)) = d.σ t₀ * t / t₀ * aux_sym_7313 D a' (Y.η M) x I
    rw [(hP I).2.2 x m]; field_simp
  obtain ⟨G, g1, g2⟩ := ac D R Q _ (b' 1) M _ _ _ (aux_lem_32283 (lm M m n) (b 1)) (y.1.trans (e 1).ge) (aux_sym_10954 z) (y.2.mono le_rfl (b 1)) γ hγ
  have ev : ∀ x ∈ D.X, eval (Y.η M x) (∑ l, C (G i l) * X l) = aux_sym_10665.aux_sym_120 D γ (Y.w M) (Y.η M · i) x := fun x m => by
    rw [g2 x m]; simp [mulVec, dotProduct]
  refine aux_lem_11087 aux_sym_7353 (aux_sym_6516 aux_sym_7353 aux_sym_7167.2 (IsHomogeneous.sum _ _ _ fun l _ => (isHomogeneous_X ℂ l).C_mul _) ?_) ev fun x m => congrArg (t' * ·) (ev x m)
  simp only [map_sum, map_mul, map_C, map_X]
  exact Finset.sum_congr rfl fun l _ => congrArg (C · * _) (f _ (by omega) _ (aux_lem_7231 (g1 i l) (aux_sym_6786 9 1).le))

end aux_sym_4729.aux_sym_6445.AuxNs1258
