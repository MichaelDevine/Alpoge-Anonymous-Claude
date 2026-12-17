import Proofs.MvPolynomial.MvpolyMatrixComplex102
import Proofs.Matrix.MatrixComplexEventually6
import Proofs.MvPolynomial.MvpolyPolyComplex28
import Proofs.MvPolynomial.MvpolyPolyMatrix245
import Proofs.Matrix.MatrixDetLinearMapLe6

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace aux_sym_4729.AuxNs3530
open Matrix MvPolynomial aux_sym_6671 aux_sym_6671.AuxStruct54 AuxNs475 Filter Topology K

open Finsupp in
theorem aux_lem_28915 {σ : Type} {b c R : ℕ} {ζ : ℂ}
    (q : ∀ z : ℂ, aux_sym_1701 b z → ∃ q : Polynomial ℚ, q.natDegree ≤ c ∧ (∀ i, aux_sym_1701 c (q.coeff i)) ∧ Polynomial.aeval ζ q = z)
    (l : c + b ≤ R) (l' : c.factorial * c ≤ R) {G : MvPolynomial σ ℂ} (h : AuxNs30 b G) : aux_sym_4942 ![ζ] R ((c.factorial : ℂ) • G) := by
  choose Q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun m => q _ (h.2 m)
  choose w aux_sym_3055 aux_sym_2416 using fun t : (σ →₀ ℕ) × ℕ => aux_sym_6412.aux_sym_713 AuxNs366.aux_sym_1298 (aux_sym_1492 t.1 t.2)
  refine ⟨∑ t ∈ G.support ×ˢ Finset.range (c + 1), monomial (Finsupp.single (.inl 0) t.2 + mapDomain .inr t.1) (w t),
    aux_sym_6412.sum_lem_74 (fun t t' e => ?_) (fun t u => ?_) fun t => (aux_sym_3055 t).trans (Nat.cast_le.2 l'), ?_⟩
  · have n : ∀ m : σ →₀ ℕ, mapDomain Sum.inr m (.inl (0 : Fin 1)) = 0 := fun m => mapDomain_notin_range _ _ (by simp)
    have e2 : t.2 = t'.2 := by simpa [n] using DFunLike.congr_fun e (.inl 0)
    simp only [e2, add_right_inj] at e
    exact Prod.ext (mapDomain_injective Sum.inr_injective e) e2
  · rw [sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), sum_single_index rfl, sum_mapDomain_index_inj Sum.inr_injective]
    exact (add_le_add (Finset.mem_range_succ_iff.1 (Finset.mem_product.1 u).2)
      ((le_totalDegree (Finset.mem_product.1 u).1).trans h.1)).trans l
  rw [map_sum, Finset.sum_product]
  refine ((congrArg _ G.as_sum).trans Finset.smul_sum).trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [smul_monomial, ← aux_sym_4257 m, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (aux_sym_1323 m)), Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aeval_monomial, prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), prod_single_index (by exact pow_zero _),
    prod_mapDomain_index_inj Sum.inr_injective, eq_intCast, ← map_intCast (C : ℂ →+* MvPolynomial σ ℂ), aux_sym_2416, monomial_eq,
    smul_eq_mul, Rat.smul_def, ← mul_assoc, C_mul, C_pow, mul_assoc]
  rfl
theorem aux_lem_30055 : mvpolyComplexDef_13 := fun R B => by
  obtain ⟨-, -, ζ, z, -, -, q, -⟩ := AuxNs366.aux_sym_4696 R {z | aux_sym_1701 R z} B fun _ h => h
  have k := fun r (P : MvPolynomial (Fin r) ℂ) => aux_lem_28915 (G := P) q (AuxNs4961.ad B le_rfl (AuxNs4961.aux_sym_151 le_rfl)) (R := A 2 R) (by
    obtain ⟨c, e⟩ := Nat.exists_eq_add_of_le' (AuxNs4961.aux_sym_2745 (j := 1) B (by decide : 2 ≤ 65536))
    refine le_trans ?_ (AuxNs4961.aux_sym_9569 B le_rfl le_rfl)
    rw [e, pow_succ]
    refine Nat.mul_le_mul_right _ ?_
    clear e
    induction c with
    | zero => decide
    | succ c h => rw [Nat.factorial_succ, pow_succ']; exact Nat.mul_le_mul_left _ (h.trans (Nat.pow_le_pow_left (by omega) _)))
  refine ⟨ζ, _, z, Nat.factorial_pos _, AuxNs4961.aux_sym_3081 B le_rfl, k, fun r S d p m p' e => d () p () p' (fun P Q u v => ?_) m⟩
  have f := fun {P} => aux_sym_6412.aux_lem_27216 (K := ℂ) (P := P) (f := (Prod.fst : Fin r × Unit → _)) (le_trans (by decide) B) Prod.fst_injective
  have := e _ (aux_lem_11790 (aux_lem_20953 (k r _ (f u)) (k r _ (f v))) (AuxNs4961.ad B le_rfl le_rfl))
  simp only [map_sub, smul_eval, eval_rename, sub_eq_zero, mul_right_inj' (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _) : (_ : ℂ) ≠ 0)] at this
  exact this

theorem aux_lem_9595 (F S) : aux_decl_964 F S := fun g nm D M R sd l b lb y ⟨cm, ay⟩ => by
  replace sd := aux_sym_3388.aux_lem_30134 sd lb
  replace l : AuxNs34 M b := ⟨l.1, l.2.1, l.2.2.trans lb⟩
  have z : aux_sym_4062 (0 : aux_sym_5046 D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have d := nm.aux_sym_8744 D D 0 y M M b sd sd l l (fun _ _ => aux_sym_6412.aux_lem_30951 (n := 0) (l.1.trans_le l.2.2) zero_le_one Int.cast_zero.symm) ay
    ⟨fun x => by simp, ⟨by rw [z, Matrix.mul_zero], cm.2⟩, fun x _ => by rw [z, zero_mulVec, zero_add]; exact cm.1⟩
  simp only [z, zero_mulVec, zero_add] at d
  have r := (nm.nm D M b sd l).r
  have B : aux_sym_6058 (F b) := sd.1.trans (J.aux_le_lem_12 g b)
  have n := ((S.C D).base M l.1 l.2.1).1.model.ne y cm.1
  obtain ⟨i, i0⟩ := Function.ne_iff.1 n
  generalize (S.C D).θ M = θ at *
  have := AuxNs366.aux_lem_10622.aux_sym_10768 B
  have : aux_sym_2733 (aux_sym_10768 B) ((S.C D).r M) 0 := ⟨r⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 B) d).comp
  have e : aux_sym_7604 (A 9 (F b)) fun x : V _ => x i = 1 ∧ ∃ a, complexDef_366 D.X θ (fun _ => θ y) (a, x) := aux_sym_10488 (aux_sym_10768 B) 9
  refine ⟨n, _, inv_ne_zero i0, fun j => AuxNs924.aux_sym_8505 (((aux_sym_3388.complex_le_lem_20 (AuxNs4961.aux_sym_7269 B) (aux_sym_5 (aux_sym_10768 B) _ 9) e (x := (θ y i)⁻¹ • θ y)
    ⟨inv_mul_cancel₀ i0, _, y, cm.1, 1, _, one_ne_zero, inv_ne_zero i0, rfl⟩).2 ((Set.countable_singleton ((θ y i)⁻¹ • θ y)).mono ?_)).1 (j, ()))
    (AuxNs4961.aux_eq_lem_6854.trans_le (AuxNs4961.aux_le_lem_6760 g (by decide)))⟩
  rintro _ ⟨u, _, _, -, _, t, -, -, ⟨⟩⟩
  exact congrArg (· • θ y) (eq_inv_of_mul_eq_one_left u)

variable {D : AuxStruct54} {M k r : ℕ} {θ : aux_sym_3583 D.n ℝ → V r}
theorem aux_lem_23327 (lv : aux_sym_6671.F.aux_sym_3085) (h : aux_sym_2962.AuxStruct50 M k θ) : AuxStruct23.aux_sym_7418 D M θ k := ⟨h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨P, p, e⟩ =>
  ⟨((h.1.choose_spec.1.full.choose_spec.2 j f).2 ⟨P, p, e⟩).1, fun γ a y u => by
    rw [e _ ((((lv D M).1 γ).1 a).1.2.le ⟨y, u, rfl⟩), e y u, pow_mul, ← aux_sym_2832.aux_lem_5346 p]
    exact congrArg (eval · P) (_root_.funext fun i => (h.2.2.1 i).2 γ a y u)⟩⟩⟩
theorem aux_eq_lem_3546 (c : aux_sym_298.AuxStruct68 D) {f y} (m : D.aux_sym_8435 f) (u : y ∈ D.X) (p) :
    W.aux_decl_266 D (c.B.col p) f y = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) (Pi.single p 1) := by
  obtain ⟨a, -, e⟩ := c.bij.2 y u
  have i : Set.InjOn (D.co D.y₀) D.X := fun x v x' v' q => (c.bij.2 x v).2.1.symm.trans ((congrArg c.pt (c.op.2.2.2.1
    ((c.bij.2 x v).2.2.trans (q.trans (c.bij.2 x' v').2.2.symm)))).trans (c.bij.2 x' v').2.1)
  rw [← (((aux_sym_10665.P.aux_sym_8271 c).1 m).differentiableAt (c.op.1.mem_nhds a)).lineDeriv_eq_fderiv]
  refine EventuallyEq.deriv_eq (((show Tendsto (fun s : ℂ => c.cd y + s • (Pi.single p 1 : Fin c.N → ℂ)) (𝓝 0) (𝓝 (c.cd y)) from
    Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually (c.op.1.mem_nhds a)).mono fun s v => congrArg f ?_)
  obtain ⟨x, w⟩ := c.bij.1 _ v
  rw [← i.leftInvOn_invFunOn x, ← (c.bij.2 _ x).2.2, w, mulVec_add, mulVec_smul, mulVec_single_one, e]
theorem aux_lem_19062 (lv : aux_sym_6671.F.aux_sym_3085) (wz : aux_sym_2902.auxDef_628) (F S) : auxDef_11108 F S := fun g nm wo aux_sym_7115 va D M R sd l c k aux_sym_5336 bs => by
  have b := ((S.C D).base M l.1 l.2.1).1
  have e : c.N = W.aux_decl_190 D := (wz D M _ _ _ l.1 l.2.1 b c _ aux_sym_10665.P.aux_sym_4150).1.trans aux_sym_6671.aux_sym_6529.AuxNs5161.aux_eq_lem_7240
  have r := J.aux_le_lem_12 g
  have h := fun β => wo D R (aux_sym_7115 D R sd).1 (aux_sym_7115 D R sd).2 (F (F R)) ((r _).trans (r _)) M k _ _ β ⟨l.1, l.2.1, l.2.2.trans ((r _).trans (r _))⟩
    ((AuxNs4961.ad (j := 8) (sd.1.trans (r R)) (AuxNs4961.aux_sym_151 (aux_sym_5336.trans (r R))) (AuxNs4961.aux_sym_151 (nm.nm D M R sd l).r)).trans (g.le _)) ⟨bs.2.2.2.1, aux_lem_23327 lv bs⟩
    fun x u => va D M R sd l x (((r _).trans (r _)).trans u)
  have p := fun i y u => aux_eq_lem_3546 c (y := y) (b.aux_sym_5811 i).1 u
  obtain ⟨N, B, Ω, pt, cd, op, h1, h2, h3, h4⟩ := c
  obtain rfl : N = W.aux_decl_190 D := e
  obtain ⟨t, P, t0, q⟩ := h B.col ⟨mulVec_injective_iff.1 op.2.2.2.1, fun i => congrArg (·.col i) op.2.2.2.2⟩
  refine ⟨t, P, t0, fun I => ⟨(q I).1, fun m => AuxNs924.aux_sym_8505 ((q I).2.1 m) ?_, fun y u => Eq.trans (congrArg (fun A => det A ^ k)
    (congrArg of (_root_.funext fun j => congrArg _ (_root_.funext fun i => (p (I j) y u i).symm)))) ((q I).2.2 y u)⟩⟩
  exact ((J.aux_lem_10807 g).mono (J.aux_lem_28344 g (a := 2) (b := 99) (by decide) R)).trans (J.aux_lem_28344 (J.aux_lem_10807 g) (a := 2) (b := 99) (by decide) R)

end aux_sym_4729.AuxNs3530
