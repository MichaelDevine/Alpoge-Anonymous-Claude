import Proofs.Galois.GaloisIntermediateFieldMvpoly2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly131
import Proofs.MvPolynomial.MvpolyMatrixDet241
import Proofs.MvPolynomial.MvpolyMatrixFinrankEqZero5

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_7103.AuxStruct4
open Matrix MvPolynomial aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_6671.H AuxNs4961
open aux_sym_6671.aux_sym_7103 hiding aux_sym_1701
open aux_sym_4729.H (Le)
open aux_sym_9078.aux_sym_3096 (mvpolyPolyCoeffDef_5 aux_sym_1037)
open aux_sym_6671.aux_sym_10665.P (aux_sym_10006)

def auxDef_11938 (b : ℕ) (f : ℕ → ℕ) : Prop := ∀ q, f q ≤ (q + 2) ^ b
section
variable {R j k : ℕ} {f g : ℕ → ℕ}
theorem aux_lem_8702 {a : ℕ} (h : a ≤ A j R) : auxDef_11938 (A j R) fun _ => a := fun q =>
  h.trans (Nat.lt_pow_self (by omega)).le
theorem aux_lem_28017 (B : aux_sym_6058 R) : auxDef_11938 (A j R) fun q => q := fun q =>
  (Nat.le_add_right q 2).trans (Nat.le_self_pow (by have := AuxNs4961.aux_sym_2745 (j := j) B (show 1 ≤ 65536 by norm_num); omega) _)
theorem aux_lem_2617 (h : auxDef_11938 (A j R) f) (e : j ≤ k) : auxDef_11938 (A k R) f := fun q =>
  (h q).trans (Nat.pow_le_pow_right (by omega) (AuxNs4961.aux_le_lem_8047 e))
theorem aux_lem_7363 (B : aux_sym_6058 R) (h : auxDef_11938 (A j R) f) (h' : auxDef_11938 (A j R) g) : auxDef_11938 (A (j + 1) R) fun q => f q * g q := fun q =>
  (Nat.mul_le_mul (h q) (h' q)).trans ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) (AuxNs4961.ad B le_rfl le_rfl)))
theorem aux_lem_4596 (B : aux_sym_6058 R) (h : auxDef_11938 (A j R) f) (m : ℕ) (hm : m ≤ A j R) : auxDef_11938 (A (j + 1) R) fun q => f q ^ m := fun q =>
  (Nat.pow_le_pow_left (h q) m).trans ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) (AuxNs4961.aux_sym_255 B le_rfl hm)))
theorem aux_lem_15926 (B : aux_sym_6058 R) (h : auxDef_11938 (A j R) f) (h' : auxDef_11938 (A j R) g) : auxDef_11938 (A (j + 1) R) fun q => f q + g q := fun q =>
  (Nat.add_le_add (h q) (h' q)).trans ((by rw [pow_succ', ← two_mul]; exact Nat.mul_le_mul_right _ (by omega) :
    (q + 2) ^ A j R + (q + 2) ^ A j R ≤ (q + 2) ^ (A j R + 1)).trans
      (Nat.pow_le_pow_right (by omega) (AuxNs4961.ad B le_rfl (AuxNs4961.aux_sym_2745 B (by norm_num)))))
end

theorem of_complex_lem_875 {z : ℂ} {R R' : ℕ} (l : R ≤ R') (h : aux_sym_4729.aux_sym_1701 R z) : aux_sym_4729.aux_sym_1701 R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 l), a.2.2.2⟩
theorem of_complex_lem_847 {α : Type} [AuxNs165 ℂ α] {R R' : ℕ} {S : α → Prop} (l : R ≤ R') (h : aux_sym_7604 R S) : aux_sym_7604 R' S :=
  fun w a w' a' e => h w a w' a' fun P Q p q =>
    e P Q ⟨p.1.trans l, fun m => of_complex_lem_875 l (p.2 m)⟩ ⟨q.1.trans l, fun m => of_complex_lem_875 l (q.2 m)⟩

section
variable {κ S A : Type} [Fintype κ] [CommRing S] [CommRing A] (Φ Ψ : MvPolynomial κ S →+* A) {e : A}
  (hC : Φ.comp C = Ψ.comp C) (hX : ∀ i, Φ (.X i) = e * Ψ (.X i))
include hC hX
theorem eq_of_mvpoly_lem_147 {P : MvPolynomial κ S} {n : ℕ} (h : P.IsHomogeneous n) : Φ P = e ^ n * Ψ P := by
  rw [map_mvPolynomial_eq_eval₂ Φ, map_mvPolynomial_eq_eval₂ Ψ, eval₂_eq', eval₂_eq', Finset.mul_sum, hC]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := h (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
  simp only [hX, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, show ∑ i, d i = n by simpa using this]
  ring
theorem poly_eval_eq_of_mvpoly_lem {j : ℕ} {p : Polynomial (MvPolynomial κ S)} (h : aux_sym_6071 j p) (y : A) :
    p.eval₂ Φ (e ^ j * y) = e ^ (j * p.natDegree) * p.eval₂ Ψ y := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, l⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  rw [eq_of_mvpoly_lem_147 Φ Ψ hC hX (h i), l, Nat.add_sub_cancel_left]
  ring
end

theorem aux_lem_22068 (ch : aux_sym_6671.N.aux_sym_8136) (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_3558 : aux_sym_6671.F.linIndepComplexCardDef) (h_step_5116 : aux_sym_6671.aux_sym_10665.subalgebraComplexDef_3) (cn : aux_sym_6671.aux_sym_10665.auxDef_10560)
    (cos : aux_sym_6671.aux_sym_7103.auxDef_12415) (sym : aux_sym_6671.aux_sym_7103.auxDef_3028) (aux_sym_2756 : aux_sym_6671.aux_sym_7103.aux_sym_10922) (aux_sym_4731 : aux_sym_4729.aux_sym_7103.aux_sym_3950) (rel : aux_sym_4729.aux_sym_7103.auxDef_3761) (aux_sym_659 : aux_sym_4729.aux_sym_7103.mvpolyDetComplexDef_4)
    (aux_sym_5299 : aux_sym_4729.aux_sym_7103.aux_sym_5562) : aux_sym_4729.aux_sym_7103.auxDef_13383 := fun D C c k wt R ζ z y α aux_sym_5952 aux_sym_7769 => by
  classical
  have B : aux_sym_6058 R := aux_sym_5952.sd.1.1
  have hn : D.n ≤ A 0 R := aux_sym_5952.sd.1.2.1.1
  have hr : c.N + k + C.r 3 ≤ R := aux_sym_5952.sd.2.2.2
  obtain ⟨Ω, _, _, aux_sym_6930, τ, e, K, c₀, t, dom, loc, e0, ⟨aux_sym_8706, hc₀⟩, aux_sym_3795, tt, ⟨I, hI⟩, sz⟩ := aux_sym_4731 D C c k wt R ζ z y α aux_sym_5952
  replace aux_sym_2756 := fun q g (h : aux_sym_4596 D q g) => aux_sym_2756 D C c k wt g h.1.1
  have h1 : c.N + 1 ≤ A 1 R := AuxNs4961.ad (j := 0) B (show c.N ≤ R by omega) (AuxNs4961.aux_sym_2745 B (by norm_num))
  have hk : k ≤ A 1 R := AuxNs4961.aux_sym_151 (show k ≤ R by omega)
  have hr1 : C.r 3 ≤ A 1 R := AuxNs4961.aux_sym_151 (show C.r 3 ≤ R by omega)
  have h_step_35353 : (c.N + 1) * k + 1 ≤ A 3 R := AuxNs4961.ad B (AuxNs4961.aux_sym_255 B h1 hk) (AuxNs4961.aux_sym_2745 B (by norm_num))
  have hIR : Fintype.card (aux_sym_6119 C c) ≤ A 3 R := by
    simp only [aux_sym_6119, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_9569 B hr1 h1) (AuxNs4961.aux_sym_255 B h1 hr1)
  obtain ⟨j, hj⟩ : ∃ j, (c.N + 1) * k + 1 = j := ⟨_, rfl⟩
  rw [hj] at h_step_35353
  simp only [hj] at sz aux_sym_2756 ⊢
  generalize aux_sym_1749 C c k = β at sz aux_sym_2756 ⊢
  have aux_sym_4243 : ∀ i, D.AuxStruct153 3 (k * 1) (aux_sym_5344 C i) := fun i => (wt.2 1 _).2 ⟨.X i, isHomogeneous_X _ i, fun x _ => (eval_X (f := C.θ 3 x) i).symm⟩
  let ev : aux_sym_3583 D.n ℝ → aux_sym_10006 D →+* ℂ := fun x => (Pi.evalRingHom (fun _ => ℂ) x).comp (aux_sym_10006 D).val.toRingHom
  have aux_sym_5955 : ∀ {κ : Type} (u : κ → Fin (C.r 3)) x, (ev x).comp (aeval (t ∘ u) : MvPolynomial κ ℂ →ₐ[ℂ] _).toRingHom =
      eval fun o => C.θ 3 x (u o) := fun u x => ringHom_ext (fun a => (congrArg (ev x) (aeval_C _ a)).trans (eval_C a).symm)
    fun o => (congrArg (ev x) (aeval_X _ o)).trans ((congrFun (tt _) x).trans (eval_X (f := fun o => C.θ 3 x (u o)) o).symm)
  have hC : ∀ {κ : Type} (u : κ → Fin (C.r 3)), ((aeval fun o => e * τ (t (u o))).toRingHom.comp MvPolynomial.C : ℂ →+* Ω) =
      (τ.toRingHom.comp (aeval (t ∘ u)).toRingHom).comp MvPolynomial.C := fun u => RingHom.ext fun a => by simp
  have hX : ∀ {κ : Type} (u : κ → Fin (C.r 3)) i, (aeval (R := ℂ) fun o => e * τ (t (u o))).toRingHom (.X i) =
      e * (τ.toRingHom.comp (aeval (R := ℂ) (t ∘ u)).toRingHom) (.X i) := fun u i => by simp
  have cone : aux_sym_10149 (aux_sym_8608 D (C.θ 3)) := fun p ⟨x, m, s, s0, hp⟩ s' h_step_5358 =>
    ⟨x, m, s' * s, mul_ne_zero h_step_5358 s0, by rw [hp, smul_smul]⟩
  obtain ⟨c₁, hc₁, ord⟩ := aux_sym_659 Ω _ aux_sym_6930 dom loc _ (fun i => e * τ (t i)) I (A 21 R) (AuxNs4961.aux_sym_7269 B)
      (AuxNs4961.aux_sym_151 (by simp only [Fintype.card_fin]; omega)) hI fun a => by
    obtain ⟨P, p0, v⟩ := aux_sym_2902.MvpolyMatrixNs39.rel h_step_5116 aux_sym_3558 three_pos dvd_rfl (aux_sym_10665.AuxNs317.aux_eq_lem_6733 ch aux_sym_10256 c)
      (G := fun o => aux_sym_5344 C (o.elim a I)) fun o => aux_sym_4243 _
    obtain ⟨e', aux_sym_7719, Q, q0, h, w⟩ := rel (Fin (C.r 3)) (Option (Fin (c.N + 1))) (aux_sym_8608 D (C.θ 3)) (Option.elim · a I) (A 1 R)
      (AuxNs4961.aux_sym_7269 B) (le_trans (by simp only [Fintype.card_fin, Fintype.card_option]; omega)
        (AuxNs4961.ad (j := 0) B (le_refl R) (AuxNs4961.aux_sym_2745 B (show 2 ≤ 65536 by norm_num))))
      (of_complex_lem_847 (AuxNs4961.aux_sym_151 (j := 1) le_rfl) aux_sym_7769) cone ⟨P, p0, by rintro _ ⟨x, m, s, -, rfl⟩; exact v x m s⟩
    exact ⟨e', aux_sym_7719.trans_eq AuxNs4961.aux_eq_lem_6854, Q, q0, h, (eq_of_mvpoly_lem_147 _ _ (hC (Option.elim · a I)) (hX _) h).trans (mul_eq_zero_of_right _ ((aux_sym_3795 _).2 fun x m =>
      (DFunLike.congr_fun (aux_sym_5955 (Option.elim · a I) x) Q).trans (w _ ⟨x, m, 1, one_ne_zero, (one_smul ℂ _).symm⟩)))⟩
  obtain ⟨c₂, hc₂, aux_sym_5299⟩ := aux_sym_5299 (A 250 R) K (C.r 3) (AuxNs4961.aux_sym_7269 B) aux_sym_8706 (AuxNs4961.aux_sym_151 (by omega))
  have h_step_24320 : c₁ ≤ A 51 R := hc₁.trans_eq AuxNs4961.aux_eq_lem_6854
  have h_step_22416 : c₂ ≤ A 280 R := hc₂.trans_eq AuxNs4961.aux_eq_lem_6854
  have aux_sym_3657 : auxDef_11938 (A 282 R) fun q => 3 * q ^ 3 :=
    aux_lem_7363 B (aux_lem_8702 (AuxNs4961.aux_sym_2745 B (by norm_num))) (aux_lem_4596 B (aux_lem_28017 B) 3 (AuxNs4961.aux_sym_2745 B (by norm_num)))
  have g1 : auxDef_11938 (A 284 R) fun q => (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (aux_sym_6119 C c) :=
    aux_lem_7363 B (aux_lem_4596 B aux_sym_3657 _ (AuxNs4961.up (AuxNs4961.aux_sym_9569 B hn (AuxNs4961.aux_sym_2745 B (by norm_num))))) (aux_lem_8702 (AuxNs4961.up hIR))
  have g2 : auxDef_11938 (A 288 R) fun q => c₁ * (j * (c₂ * ((3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (aux_sym_6119 C c))) *
      ((3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (aux_sym_6119 C c))) :=
    aux_lem_7363 B (aux_lem_8702 (AuxNs4961.up h_step_24320)) (aux_lem_7363 B (aux_lem_7363 B (aux_lem_8702 (AuxNs4961.up h_step_35353)) (aux_lem_7363 B (aux_lem_8702 (AuxNs4961.up h_step_22416)) g1))
      (aux_lem_2617 g1 (by norm_num)))
  have aux_sym_8244 := aux_lem_4596 (j := 295) B (aux_lem_15926 (j := 294) B (aux_lem_15926 (j := 293) B (aux_lem_15926 (j := 292) B
    (aux_lem_15926 (j := 291) B (aux_lem_2617 g2 (by norm_num)) (aux_lem_4596 (j := 290) B (aux_lem_15926 (j := 289) B
      (aux_lem_15926 (j := 288) B g2 (aux_lem_28017 B)) (aux_lem_8702 (AuxNs4961.aux_sym_2745 B (by norm_num)) : auxDef_11938 (A 289 R) fun _ => 2)) c₀ (AuxNs4961.up hc₀)))
    (aux_lem_8702 (AuxNs4961.up h_step_35353) : auxDef_11938 (A 292 R) fun _ => j)) (aux_lem_2617 g1 (by norm_num)))
    (aux_lem_8702 (AuxNs4961.aux_sym_2745 B (by norm_num)) : auxDef_11938 (A 294 R) fun _ => 2)) c₂ (AuxNs4961.up h_step_22416)
  refine ⟨A 296 R, AuxNs4961.aux_le_lem_8047 (by norm_num), fun q q0 => ?_⟩
  obtain ⟨T, t1, t2, aux_sym_9222⟩ := cos D q q0
  let b : ∀ g, aux_sym_4596 D q g → aux_sym_6119 C c → aux_sym_10006 D := fun g h a => ⟨z • β g a, (aux_sym_10006 D).smul_mem (aux_sym_2756 q g h a).1 z⟩
  obtain ⟨S, s0, aux_sym_6263⟩ : ∃ S : Finset (D.X → ℂ), S.card ≤ (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (aux_sym_6119 C c) ∧
      ∀ f, f ∈ S ↔ ∃ g h a, f = D.X.restrict (b g h a).1 := by
    refine ⟨(T ×ˢ Finset.univ).image fun p => D.X.restrict (z • β p.1 p.2), Finset.card_image_le.trans
      ((Finset.card_product _ _).trans_le (Nat.mul_le_mul_right _ t1)), fun f => Finset.mem_image.trans
        ⟨fun ⟨p, a, e⟩ => ⟨p.1, t2 _ (Finset.mem_product.1 a).1, p.2, e.symm⟩, ?_⟩⟩
    rintro ⟨_, h, a, rfl⟩
    obtain ⟨s, m, δ, g, rfl⟩ := (aux_sym_9222 _ h).1
    exact ⟨(s, a), by simpa using m, funext fun x => congrArg (z • ·) ((aux_sym_2756 q s (t2 s m) a).2 δ g x x.2).1.symm⟩
  have num := aux_sym_8244 q
  beta_reduce at num
  generalize (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (aux_sym_6119 C c) = d at num s0
  have sl : ∀ α h a γ g, ∀ x ∈ D.X, aux_sym_10665.aux_sym_120 D γ (k * j) (b α h a).1 x = (b _ ((aux_sym_9222 α h).2 γ g) a).1 x := fun α h a γ g x m =>
    (mul_div_assoc _ _ _).trans (congrArg (z * ·) ((aux_sym_2756 q α h a).2 γ g x m).2.symm)
  obtain ⟨p, p1, p2, aux_sym_838, aux_sym_2364⟩ := sym D 3 k j _ _ S wt fun f m =>
    let ⟨α, h, a, e⟩ := (aux_sym_6263 f).1 m
    ⟨_, (b α h a).2, e, fun γ g => (aux_sym_6263 _).2 ⟨_, (aux_sym_9222 α h).2 γ g, a, funext fun x => sl α h a γ g x x.2⟩⟩
  obtain ⟨n, p', n0, s1, s2, aux_sym_7098, aux_sym_9858⟩ := aux_sym_5299 Ω _ aux_sym_6930 ({g // aux_sym_4596 D q g ∧ (aux_sym_192 D g y = y ∧ aux_sym_235 (aux_sym_9700 R) q α g)} × aux_sym_6119 C c) _
    (fun f => e ^ j * τ (b _ f.1.2.1 f.2)) j _ (c₁ * (j * (c₂ * d) * d)) _ p ((sz q _ q0).imp fun _ h => ⟨h.1, h.2.1, fun a m => h.2.2 a
      (m.imp_right fun ⟨f, w⟩ => ⟨⟨_, _, _, f.1.2.1.1, f.1.2.2, rfl⟩, w⟩)⟩) p1 (p2.trans_le s0) aux_sym_838 fun f =>
    (poly_eval_eq_of_mvpoly_lem _ _ (hC id) (hX id) aux_sym_838 _).trans (mul_eq_zero_of_right _ ((Polynomial.hom_eval₂ p _ τ.toRingHom _).symm.trans
      ((aux_sym_3795 _).2 fun x m => (Polynomial.hom_eval₂ p _ (ev x) _).trans ((congrArg (p.eval₂ · _) (aux_sym_5955 id x)).trans
        ((aux_sym_2364 ⟨x, m⟩ _).trans (Finset.prod_eq_zero ((aux_sym_6263 _).2 ⟨_, f.1.2.1, f.2, rfl⟩) (sub_self _)))))))
  refine ⟨n, p', n0, ⟨s1.1, s1.2.1.trans num, fun i => (s1.2.2 i).mono num (pow_le_pow_right₀ one_le_two num)⟩,
    aux_sym_7098, fun g h fx a x₀ m₀ => by_contra fun ne => ?_⟩
  let F : aux_sym_10006 D → aux_sym_10006 D := fun f => p'.eval₂ (eval₂Hom (Int.castRingHom _) t) (n * f)
  have aux_sym_8653 : ∀ f x, (F f).1 x = p'.eval₂ (aux_sym_1037 (C.θ 3 x)) (n * f.1 x) := fun f x => (Polynomial.hom_eval₂ p' _ (ev x) _).trans
    (congrArg₂ p'.eval₂ (ringHom_ext' (RingHom.ext_int _ _) fun i => (congrArg (ev x) (eval₂Hom_X' _ _ i)).trans
      ((congrFun (tt i) x).trans (aeval_X _ i).symm)) (by rw [map_mul, map_natCast]; rfl))
  obtain ⟨S', aux_sym_4813, h_step_43021⟩ : ∃ S' : Finset (D.X → ℂ), S'.card ≤ S.card ∧
      ∀ f, f ∈ S' ↔ f ≠ 0 ∧ ∃ α h a, f = D.X.restrict (F (b α h a)).1 :=
    ⟨(S.image fun f (x : D.X) => p'.eval₂ (aux_sym_1037 (C.θ 3 x)) (n * f x)).erase 0, Finset.card_erase_le.trans Finset.card_image_le,
      fun f => Finset.mem_erase.trans (and_congr_right' (Finset.mem_image.trans ⟨fun ⟨u, m, e⟩ =>
        let ⟨α, h, a, k⟩ := (aux_sym_6263 u).1 m; ⟨α, h, a, e.symm.trans (k ▸ funext fun x => (aux_sym_8653 _ _).symm)⟩,
        fun ⟨α, h, a, e⟩ => ⟨_, (aux_sym_6263 _).2 ⟨α, h, a, rfl⟩, (e.trans (funext fun x => aux_sym_8653 _ _)).symm⟩⟩))⟩
  obtain ⟨P, -, aux_sym_3199, aux_sym_7320, aux_sym_2948⟩ := sym D 3 k (j * p'.natDegree) _ _ S' wt fun f m => by
    obtain ⟨aux_sym_1305, α, h, a, rfl⟩ := (h_step_43021 f).1 m
    refine ⟨_, (F _).2, rfl, fun γ g => ?_⟩
    have J : ∀ x ∈ D.X, D.aux_sym_9256 (aux_sym_10665.aux_sym_364 D γ) x ≠ 0 := fun x m => (aux_sym_10665.P.aux_sym_8275 cn (aux_sym_2902.aux_sym_4503.aux_decl_416 g) m).1
    refine (h_step_43021 _).2 ⟨fun k => aux_sym_1305 (funext fun x => ?_), _, (aux_sym_9222 α h).2 γ g, a, funext fun x => ?_⟩
    · obtain ⟨w, m, e⟩ := (aux_sym_2902.aux_sym_4503.aux_decl_416 g).2.ge x.2
      exact (congrArg _ e.symm).trans ((div_eq_zero_iff.1 (congrFun k ⟨w, m⟩)).resolve_right (pow_ne_zero _ (J w m)))
    refine (div_eq_iff (pow_ne_zero _ (J x x.2))).2 ?_
    change _ = (F (b (α * aux_sym_5088 γ) ((aux_sym_9222 α h).2 γ g) a)).1 x * _
    rw [aux_sym_8653, aux_sym_8653, (div_eq_iff (pow_ne_zero _ (J x x.2))).1 (sl α h a γ g x x.2), pow_mul, pow_mul _ k,
      ← mul_assoc, mul_comm, mul_comm (p'.eval₂ _ _)]
    exact poly_eval_eq_of_mvpoly_lem _ _ (RingHom.ext_int _ _) (fun i => by simpa [aux_sym_1037, aux_sym_5344, aux_sym_10665.aux_sym_364] using (aux_sym_4243 i).2 γ g x x.2) aux_sym_7098 _
  choose! G hG using fun f (m : f ∈ S') => show ∃ G : aux_sym_10006 D, f = D.X.restrict G.1 from let ⟨_, _, _, e⟩ := ((h_step_43021 f).1 m).2; ⟨_, e⟩
  have m := (h_step_43021 _).2 ⟨fun k => ne ((aux_sym_8653 _ _).symm.trans (congrFun k ⟨x₀, m₀⟩)), g, h, a, rfl⟩
  have aux_sym_7413 : ∀ f f' : aux_sym_10006 D, (∀ x ∈ D.X, f.1 x = f'.1 x) → τ f = τ f' := fun f f' h =>
    sub_eq_zero.1 ((map_sub τ _ _).symm.trans ((aux_sym_3795 _).2 fun x m => sub_eq_zero.2 (h x m)))
  have E : aeval (fun i => e * τ (t i)) (P.coeff 0) = ∏ f ∈ S', e ^ (j * p'.natDegree) * -τ (G f) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, ← aux_sym_3199]
    refine (eq_of_mvpoly_lem_147 _ _ (hC id) (hX id) (aux_sym_7320 0)).trans (congrArg _ ((aux_sym_7413 _ (∏ f ∈ S', -G f) fun x m => ?_).trans (by simp)))
    refine (DFunLike.congr_fun (aux_sym_5955 id x) _).trans ((Polynomial.eval₂_at_zero _).symm.trans ((aux_sym_2948 ⟨x, m⟩ 0).trans
      (.trans (Finset.prod_congr rfl fun f a => ?_) (map_prod (ev x) _ _).symm)))
    exact (zero_sub _).trans (congrArg _ (congrFun (hG f a) _))
  have fl : aux_sym_6930.Flat _ (p'.eval₂ (eval₂Hom (Int.castRingHom Ω) fun o => e * τ (t o)) (n * (e ^ j * τ (b g h a)))) := aux_sym_9858 (⟨g, h, fx⟩, a)
  rw [mul_left_comm (n : Ω), poly_eval_eq_of_mvpoly_lem (eval₂Hom (Int.castRingHom Ω) fun o => e * τ (t o))
      (τ.toRingHom.comp (eval₂Hom (Int.castRingHom _) t)) (e := e) (RingHom.ext_int _ _) (by simp) aux_sym_7098,
    show p'.eval₂ (τ.toRingHom.comp (eval₂Hom (Int.castRingHom _) t)) (n * τ (b g h a)) = τ (F (b g h a)) from
      .symm ((Polynomial.hom_eval₂ p' _ τ.toRingHom _).trans (by rw [map_mul, map_natCast]; rfl)),
    aux_sym_7413 (F (b g h a)) (G (D.X.restrict (F (b g h a)).1)) fun x k => congrFun (hG _ m) ⟨x, k⟩] at fl
  obtain ⟨f, f1, f2⟩ := Finset.prod_eq_zero_iff.1 (E.symm.trans (ord _ _ (aux_sym_7320 0) fun w l => by
    rw [E, ← Finset.mul_prod_erase _ _ m, mul_neg, neg_mul_comm]
    exact AuxNs1660.aux_lem_4758 fl _ w (l.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ s2)
      (aux_sym_3199.trans_le (aux_sym_4813.trans s0)))))))
  exact ((h_step_43021 f).1 f1).1 ((hG f f1).trans (funext fun x => (aux_sym_3795 _).1 (neg_eq_zero.1
    ((mul_eq_zero.1 f2).resolve_left (pow_ne_zero _ e0))) x x.2))


end aux_sym_4729.aux_sym_7103.AuxStruct4
