import Proofs.NumberField.NumberFieldMvpolyMatrix126
import Proofs.Derivation.DerivationMvpolyMatrix92
import Proofs.IntermediateField.IntermediateFieldMatrixFinrankEq4
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq38
import Proofs.MvPolynomial.MvpolyMatrixDetEq78
import Proofs.Matrix.MatrixDetRingHomEq25
import Proofs.Derivation.DerivationPolyMatrix2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.C.AuxNs6089
open Matrix Finset Filter Topology aux_sym_6671 aux_sym_6671.aux_sym_7961 aux_sym_6671.aux_sym_7961.P
open aux_sym_2962 (AuxStruct76)
open AuxNs6498 (aux_decl_38)
open aux_sym_4702 (aux_sym_4014 aux_sym_6157 AuxNs895 Is)
open aux_sym_10665.P (aux_sym_10006)
variable {D : AuxStruct54} {K : AuxStruct76 D} {μ : aux_sym_601 K} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {ψ : T.F →+* μ.M} {f f' : aux_sym_3583 D.n ℝ → ℂ} {a a' : μ.M}
  {F G : T.R} {j : ℕ}
local notation "w243174" => algebraMap ℂ (aux_sym_601.M μ)

variable (μ) in
def aux_sym_10258 (f : aux_sym_3583 D.n ℝ → ℂ) (a : μ.M) : Prop := ∀ y ∈ D.X, aux_sym_9184 μ y a (f y)
variable (μ) in
theorem aux_sym_10258.ex (h : f ∈ D.aux_sym_4913) : ∃ a, aux_sym_10258 μ f a :=
  (μ.aux_sym_10745 f h 1 (aux_sym_10006 D).one_mem).imp fun _ q y hy => ⟨(q y hy one_ne_zero).1, (mul_one _).symm.trans (q y hy one_ne_zero).2⟩
theorem aux_sym_10258.eq (h : aux_sym_10258 μ f a) (h' : aux_sym_10258 μ f' a') (e : ∀ y ∈ D.X, f y = f' y) : a = a' :=
  aux_eq_lem_14196 fun y hy _ => by rw [(h y hy).2, e y hy]; exact h' y hy
theorem aux_sym_10258.mul (h : aux_sym_10258 μ f a) (h' : aux_sym_10258 μ f' a') : aux_sym_10258 μ (fun y => f y * f' y) (a * a') := fun y hy => (h y hy).mul hy (h' y hy)
theorem aux_sym_10258.pow (h : aux_sym_10258 μ f a) (n : ℕ) : aux_sym_10258 μ (fun y => f y ^ n) (a ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fun y hy => aux_sym_9184.aux_sym_62 hy
  | succ n ih => simp only [pow_succ]; exact ih.mul h
theorem aux_sym_10258.const (z : ℂ) : aux_sym_10258 μ (fun _ => z) (aux_sym_2996 z) := fun _ hy => aux_sym_9184.const hy z
theorem aux_sym_10258.aux_sym_1508 (h : aux_sym_10258 μ f a) (p : Fin K.N) :
    aux_sym_10258 μ (fun y => fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (Pi.single p 1)) (μ.ξ (K.Bᵀ p) a) := fun y hy =>
  ⟨mem_of_complex_lem_68 hy (h y hy).1 _, by
    show _ = fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (Pi.single p 1)
    rw [Filter.EventuallyEq.fderiv_eq (f := fun u => μ.val (K.pt u) a) (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ hy).1)
      fun u p => (h _ (K.bij.1 u p).1).2.symm), ((μ.hom _ hy).2.2.2 _ (h _ hy).1).2.2.2.2.2]
    exact congrArg (fun z => μ.val y (μ.ξ z a)) (mulVec_single_one K.B p).symm⟩
def aux_sym_9497 (Z : Fin (K.N + 1) → μ.M) : μ.M :=
  (of fun i => Fin.cons (Z i) fun p => μ.ξ (K.Bᵀ p) (Z i) : Matrix (Fin (K.N + 1)) (Fin (K.N + 1)) μ.M).det
theorem aux_sym_10258.aux_decl_357 {Θ : Fin (K.N + 1) → aux_sym_3583 D.n ℝ → ℂ} {Z : Fin (K.N + 1) → μ.M} (h : ∀ i, aux_sym_10258 μ (Θ i) (Z i)) :
    aux_sym_10258 μ (aux_sym_2902.aux_decl_357 K.toAuxStruct68 Θ) (aux_sym_9497 Z) := fun y hy => by
  unfold aux_sym_9497 aux_sym_2902.aux_decl_357
  refine AuxNs3395.det hy fun i j => ?_
  refine Fin.cases ?_ (fun p => ?_) j
  exacts [h i y hy, (h i).aux_sym_1508 p y hy]
theorem aux_sym_10258.aux_sym_3805 (h : aux_sym_10258 μ (aux_sym_3821 o F) a) (h' : aux_sym_10258 μ (aux_sym_3821 o G) a') : aux_sym_10258 μ (aux_sym_3821 o (F * G)) (a * a') := fun y hy => by
  rw [aux_eq_lem_1122]; exact h.mul h' y hy
theorem aux_sym_10258.aux_lem_8890 (h : aux_sym_10258 μ (aux_sym_3821 o F) a) (n : ℕ) : aux_sym_10258 μ (aux_sym_3821 o (F ^ n)) (a ^ n) := fun y hy => by
  rw [aux_sym_3821, map_pow]; exact h.pow n y hy
theorem aux_lem_17953 (h : T.aux_sym_235 j F) (n : ℕ) : T.aux_sym_235 (n * j) (F ^ n) := fun s x => by
  have := h s x
  simp only at this ⊢
  rw [map_pow, map_pow, this, mul_pow, pow_mul']

variable (μ) in
def aux_sym_5412 : Subring μ.M where
  carrier := {a | ∃ f ∈ D.aux_sym_4913, aux_sym_10258 μ f a}
  mul_mem' := fun ⟨_, p, q⟩ ⟨_, r, s⟩ => ⟨_, (aux_sym_10006 D).mul_mem p r, q.mul s⟩
  one_mem' := ⟨_, (aux_sym_10006 D).one_mem, fun _ hy => aux_sym_9184.aux_sym_62 hy⟩
  add_mem' := fun ⟨_, p, q⟩ ⟨_, r, s⟩ => ⟨_, (aux_sym_10006 D).add_mem p r, fun y hy => (q y hy).add hy (s y hy)⟩
  zero_mem' := ⟨_, (aux_sym_10006 D).zero_mem, fun _ hy => aux_sym_9184.aux_sym_256 hy⟩
  neg_mem' := fun ⟨_, p, q⟩ => ⟨_, (aux_sym_10006 D).neg_mem p, fun y hy => (q y hy).aux_sym_191 hy⟩
theorem mem_of_complex_lem_65 (z : ℂ) : aux_sym_2996 z ∈ aux_sym_5412 μ := ⟨_, (aux_sym_10006 D).algebraMap_mem z, aux_sym_10258.const z⟩
theorem aux_mem_lem_145 (aux_sym_5355 : aux_sym_298.auxDef_229) (p : Fin K.N) (a : μ.M) (h : a ∈ aux_sym_5412 μ) : μ.ξ (K.Bᵀ p) a ∈ aux_sym_5412 μ := by
  obtain ⟨𝓗, h1, h2, -⟩ := aux_sym_5355 D K.toAuxStruct68
  obtain ⟨f, hf, l⟩ := h
  exact ⟨_, (h1 _).1 (h2 (fun v => f (K.pt v)) ((h1 _).2 (aux_sym_298.MatrixDetNs28.aux_sym_9876 hf fun y hy =>
    congrArg f (K.bij.2 y hy).2.1)) (Pi.single p 1)), l.aux_sym_1508 p⟩
theorem mem_of_complex_lem_143 (aux_sym_5355 : aux_sym_298.auxDef_229) (x : aux_sym_3583 D.n ℂ) (a : μ.M) (h : a ∈ aux_sym_5412 μ) : μ.ξ x a ∈ aux_sym_5412 μ := by
  obtain ⟨𝓗, h1, -, h3, -⟩ := aux_sym_5355 D K.toAuxStruct68
  have v : ∀ p, μ.v p ∈ aux_sym_5412 μ := fun p => ⟨_, (h1 _).1 (h3 p), fun y hy => (μ.hom y hy).2.1 p⟩
  have Z : ∀ i j, ad D.L μ.M (K.B.map aux_sym_2996 *ᵥ μ.v) i j ∈ aux_sym_5412 μ :=
    aux_sym_7747 D.L.c (aux_sym_5080 (A := K.B.map aux_sym_2996) (fun k p => mem_of_complex_lem_65 (K.B k p)) v)
  have two := mem_of_complex_lem_65 (μ := μ) 2⁻¹
  rw [map_inv₀, map_ofNat] at two
  rw [μ.ch]
  refine sum_mem fun p _ => mul_mem ?_ (aux_mem_lem_145 aux_sym_5355 p a h)
  rw [congrFun (μ.aux_sym_1878 x) p]
  exact aux_sym_5080 (A := K.A.map aux_sym_2996) (fun p i => mem_of_complex_lem_65 (K.A p i)) (aux_sym_5080 (x := aux_sym_2996 ∘ x) (aux_mem_lem_1263 Z two) fun k => mem_of_complex_lem_65 (x k)) p
theorem aux_mem_lem_1954 (aux_sym_5355 : aux_sym_298.auxDef_229) {Z : Fin (K.N + 1) → μ.M} (h : ∀ i, Z i ∈ aux_sym_5412 μ) : aux_sym_9497 Z ∈ aux_sym_5412 μ := by
  unfold aux_sym_9497
  refine (aux_sym_4191.det (e := 0) fun i j => .aux_decl_157 ?_).aux_sym_249
  refine Fin.cases ?_ (fun p => ?_) j
  exacts [h i, aux_mem_lem_145 aux_sym_5355 p _ (h i)]
theorem aux_eq_lem_6195 (c : aux_sym_7961.AuxNs165 μ K.N) : (of fun b p => c.δ b (μ.v p)) * (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)) = 1 :=
  Matrix.ext fun b j => (c.sp b (c.t j)).symm.trans ((c.dt b j).trans Matrix.one_apply.symm)
theorem aux_eq_lem_8757 (g : T.G) (hF : T.aux_sym_235 j F) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) :
    aux_sym_3821 o (T.ρ g⁻¹ F) y * D.aux_sym_9256 (aux_decl_38 (o.mat g)) y ^ (T.k * j) = aux_sym_3821 o F (aux_sym_4062 (o.mat g) *ᵥ y) := by
  obtain ⟨s, hs, e⟩ := (o.sc y hy).2 g
  have e1 := T.aux_sym_2867 g⁻¹ F (g • o.sec y)
  rw [inv_smul_smul] at e1
  rw [pow_mul, ← e, aux_sym_3821, e1, mul_comm]
  exact (hF s _).symm.trans (congrArg (T.ev · F) hs.symm)

variable (aux_sym_3262 : aux_decl_878 μ o m ψ)
include aux_sym_3262
theorem aux_sym_4111 {u : T.F} (hF : T.aux_sym_235 j F) (hG : T.aux_sym_235 j G) (e : T.φ u * T.ι G = T.ι F) (h : aux_sym_10258 μ (aux_sym_3821 o F) a)
    (h' : aux_sym_10258 μ (aux_sym_3821 o G) a') : ψ u * a' = a := by
  by_cases z : G = 0
  · have z' : F = 0 := aux_injective_lem_259 (by rw [← e, z, map_zero, mul_zero])
    have k : aux_sym_10258 μ (fun _ => 0) 0 := fun _ hy => aux_sym_9184.aux_sym_256 hy
    rw [h.eq k fun y _ => by rw [z', aux_sym_3821, map_zero], h'.eq k fun y _ => by rw [z, aux_sym_3821, map_zero], mul_zero]
  obtain ⟨y, hy, n⟩ := aux_ne_zero_lem_750 (o := o) hG z
  have fb : ∀ F : T.R, F ∈ T.aux_sym_35 ⊥ := fun F g k => by rw [Subgroup.mem_bot.1 k, map_one]; rfl
  refine aux_eq_lem_10933 hy (((eventually_nhds_ne_zero_lem μ hG hy n).and self_mem_nhdsWithin).mono fun x ⟨p, q⟩ => ⟨_, ?_, h x q⟩)
  have v := (aux_sym_3262.val (o.sec x) u (aux_sym_3821 o F x / aux_sym_3821 o G x)).1 ⟨j, F, fb F, G, fb G, hF, hG, p, e, div_mul_cancel₀ _ p⟩
  rw [(o.sc x q).1] at v
  have := aux_sym_9184.mul q v (h' x q)
  rwa [div_mul_cancel₀ _ p] at this
theorem lam (h : K.N = T.n) : ∃ l : μ.M, ∀ (z : Fin (T.n + 1) → T.R) (J : T.R) (t : Fin T.n → T.F) (Z : Fin (K.N + 1) → μ.M) (aux_sym_1634 : μ.M),
    (∀ i, T.aux_sym_235 1 (z i)) → z 0 ≠ 0 → T.aux_sym_235 (T.k * (T.n + 1) + 1) J → (∀ b, T.φ (t b) = T.ι (z b.succ) / T.ι (z 0)) →
    T.ι J = T.ι (z 0) ^ (T.k * (T.n + 1)) * T.aux_sym_10069 t → (∀ i, aux_sym_10258 μ (aux_sym_3821 o (z (i.cast (congrArg (· + 1) h)))) (Z i)) →
    aux_sym_10258 μ (aux_sym_3821 o J) aux_sym_1634 → aux_sym_1634 = l * aux_sym_9497 Z ^ T.k := by
  obtain ⟨a₀, -⟩ := ((aux_lem_21571 T).2.2 m K.N).1 h (o.sec D.y₀)
  have c1 := (((aux_lem_21571 T).2.2 m _).2 a₀).1
  obtain ⟨c, hc, -⟩ := aux_sym_3262.co _ a₀
  obtain ⟨ν, hν⟩ := aux_sym_10258.ex μ (aux_mem_lem_2616 o (j := 1) T.aux_sym_5277.2)
  have aux_sym_6643 := (isUnit_det_of_left_inverse (aux_eq_lem_6195 c)).ne_zero
  refine ⟨ν * ψ (T.h * (of fun a j : Fin K.N => T.d (a.cast h) (a₀.t j)).det ^ T.k) /
    (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det ^ T.k, fun z J t Z aux_sym_1634 aux_sym_7014 z0 aux_sym_10016 ht hj aux_sym_5944 aux_sym_5952 => ?_⟩
  have e1 : (of fun a b => T.d a (t b)).det = (of fun a j : Fin K.N => T.d (a.cast h) (a₀.t j)).det *
      (of fun j b : Fin K.N => a₀.d j (t (b.cast h))).det := by
    rw [← det_mul, ← det_submatrix_equiv_self (finCongr h) (of fun a b => T.d a (t b))]
    exact congrArg det (Matrix.ext fun a b => c1 _ _)
  have e2 : (of fun p b : Fin K.N => μ.ξ (K.Bᵀ p) (ψ (t (b.cast h)))).det = (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det *
      ψ (of fun j b : Fin K.N => a₀.d j (t (b.cast h))).det := by
    rw [RingHom.map_det, ← det_mul]
    exact congrArg det (Matrix.ext fun p b => (aux_sym_8303.aux_decl_24 ψ c1 _ _).trans (sum_congr rfl fun j _ => by rw [(hc j).1]; rfl))
  have aux_sym_9445 : ∀ b : Fin K.N, Z b.succ = ψ (t (b.cast h)) * Z 0 := fun b => (aux_sym_4111 aux_sym_3262 (aux_sym_7014 (b.cast h).succ) (aux_sym_7014 0)
    (by rw [ht, div_mul_cancel₀ _ ((map_ne_zero_iff _ aux_injective_lem_259).2 z0)]) (aux_sym_5944 b.succ) (aux_sym_5944 0)).symm
  have d := aux_lem_17953 (aux_sym_7014 0) (T.k * (T.n + 1))
  rw [mul_one] at d
  have aux_sym_7858 := aux_sym_4111 aux_sym_3262 (u := T.h * (of fun a b => T.d a (t b)).det ^ T.k) aux_sym_10016 (aux_lem_20664 d (j' := 1) T.aux_sym_5277.2)
    (by rw [hj, aux_sym_6157.aux_sym_10069, map_mul T.ι, map_pow T.ι]; ring) aux_sym_5952 ((aux_sym_10258.aux_lem_8890 (F := z 0) (aux_sym_5944 0) _).aux_sym_3805 hν)
  have hp : Z 0 ^ (T.k * (T.n + 1)) = (Z 0 ^ (K.N + 1)) ^ T.k := by rw [← h, pow_mul']
  rw [← aux_sym_7858, aux_sym_9497, aux_lem_10752 (fun p => μ.ξ (K.Bᵀ p)) Z _ aux_sym_9445, e1, e2, hp, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ aux_sym_6643)]
  simp only [map_mul, map_pow, mul_pow]
  ring
omit aux_sym_3262

theorem aux_lem_4725 (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (cn : aux_sym_10665.auxDef_10560) (aux_sym_5355 : aux_sym_298.auxDef_229) (el : aux_sym_2962.nhdsNormExpDef) (aux_sym_5495 : AuxNs1543) (ln : auxDef_7493) : complexDef_246 := by
  intro T D o C m hm K h
  obtain ⟨μ⟩ := aux_sym_5495 D K
  obtain ⟨ψ, aux_sym_3262⟩ := ln T D o C m hm K μ
  obtain ⟨l, hl⟩ := lam aux_sym_3262 h
  obtain ⟨c, aux_sym_8599, r⟩ := aux_lem_15671 fun _ : Unit => l
  have main : ∀ I, ∀ y ∈ D.X, aux_sym_3821 o (m.J I) y =
      μ.val c l * aux_sym_2902.aux_decl_357 K.toAuxStruct68 (fun i => aux_sym_3821 o (m.z (I (i.cast (congrArg (· + 1) h))))) y ^ T.k := fun I y hy => by
    choose t ht using fun b : Fin T.n => (T.aux_sym_1453 _).2 ⟨1, _, _, m.aux_sym_7014 (I b.succ), m.aux_sym_7014 (I 0), rfl⟩
    have e := m.jac I t ht
    have aux_sym_10016 := AuxNs64.P.aux_lem_23440 (m := m) I
    by_cases z0 : m.z (I 0) = 0
    · have aux_sym_1305 : aux_sym_3821 o (m.z (I ((0 : Fin (K.N + 1)).cast (congrArg (· + 1) h)))) = fun _ => 0 :=
        funext fun _ => (congrArg (T.ev _) z0).trans (map_zero _)
      have aux_sym_3336 : m.J I = 0 := aux_injective_lem_259 (by
        rw [e, z0, map_zero, zero_pow (Nat.mul_pos T.kpos T.n.succ_pos).ne', zero_mul])
      have aux_sym_6643 : aux_sym_2902.aux_decl_357 K.toAuxStruct68 (fun i => aux_sym_3821 o (m.z (I (i.cast (congrArg (· + 1) h))))) y = 0 :=
        det_eq_zero_of_row_eq_zero 0 fun j => by
          refine Fin.cases (congrFun aux_sym_1305 y) (fun p => ?_) j
          show fderiv ℂ (fun v => aux_sym_3821 o (m.z (I ((0 : Fin (K.N + 1)).cast (congrArg (· + 1) h)))) (K.pt v)) _ _ = 0
          rw [aux_sym_1305]; simp
      rw [aux_sym_3336, aux_sym_6643, zero_pow T.kpos.ne', mul_zero, aux_sym_3821, map_zero]
    have aux_sym_8060 : ∀ g, aux_sym_2962.aux_sym_9710 D g → aux_sym_3821 o (m.J I) (aux_sym_4062 g *ᵥ c) =
        μ.val c l * aux_sym_2902.aux_decl_357 K.toAuxStruct68 (fun i => aux_sym_3821 o (m.z (I (i.cast (congrArg (· + 1) h))))) (aux_sym_4062 g *ᵥ c) ^ T.k := fun g hg => by
      obtain ⟨g, rfl⟩ := (o.inj.2 g).2 (aux_sym_7922.aux_exists_lem_317 hg.1)
      obtain ⟨π, p, -⟩ := (aux_lem_21571 T).2.1 g
      have can := o.can.1 g⁻¹
      choose Z aux_sym_5944 using fun i : Fin (K.N + 1) => aux_sym_10258.ex μ (aux_mem_lem_2616 o (can.2.1 1 _ (m.aux_sym_7014 (I (i.cast (congrArg (· + 1) h))))))
      obtain ⟨aux_sym_1634, aux_sym_5952⟩ := aux_sym_10258.ex μ (aux_mem_lem_2616 o (can.2.1 _ _ aux_sym_10016))
      have q := hl (fun i => (T.ρ g⁻¹).toRingEquiv (m.z (I i))) _ (fun b => π (t b)) Z aux_sym_1634 (fun i => can.2.1 1 _ (m.aux_sym_7014 _))
        ((map_ne_zero_iff _ (T.ρ g⁻¹).toRingEquiv.injective).2 z0) (can.2.1 _ _ aux_sym_10016)
        (fun b => (p _).trans (by rw [ht, map_div₀]; exact congrArg₂ _ (aux_eq_lem_9955 _ _) (aux_eq_lem_9955 _ _)))
        (by rw [can.2.2 t (fun b => π (t b)) fun b => p _, ← aux_eq_lem_9955 _ (m.J I), ← aux_eq_lem_9955 _ (m.z (I 0)), e, map_mul, map_pow]) aux_sym_5944 aux_sym_5952
      have v : aux_sym_3821 o (T.ρ g⁻¹ (m.J I)) c = _ :=
        (aux_sym_5952 c aux_sym_8599).2.symm.trans ((congrArg (μ.val c) q).trans (aux_sym_9184.mul aux_sym_8599 ⟨r (), rfl⟩ ((aux_sym_10258.aux_decl_357 aux_sym_5944).pow T.k c aux_sym_8599)).2)
      have w := (aux_sym_7103.P.aux_eq_lem_1532 K.toAuxStruct68 (fun i x hx => eq_div_of_mul_eq (pow_ne_zero _ (aux_sym_7103.P.aux_sym_6258 cn hg.1 hx))
        (aux_eq_lem_8757 (o := o) g (m.aux_sym_7014 (I (i.cast (congrArg (· + 1) h)))) hx)) aux_sym_8599).trans
        (aux_sym_7103.P.aux_eq_lem_2836 K.toAuxStruct68 hc ce cn (k := T.k * 1) hg.1 aux_sym_8599 fun i => (aux_mem_lem_2616 o (m.aux_sym_7014 (I (i.cast (congrArg (· + 1) h))))).1)
      have w' := (eq_div_iff (pow_ne_zero _ (aux_sym_7103.P.aux_sym_6258 cn hg.1 aux_sym_8599))).1 w
      have ex : T.k * (T.k * (T.n + 1) + 1) = ((K.N + 1) * (T.k * 1) + 1) * T.k := by rw [h]; ring
      rw [← aux_eq_lem_8757 g aux_sym_10016 aux_sym_8599, v, ex, pow_mul, mul_assoc, ← mul_pow]
      exact congrArg (fun s => μ.val c l * s ^ T.k) w'
    obtain ⟨Y, hY, -, aux_sym_5223⟩ := (hc D.n D.L c (aux_sym_298.aux_sym_9507.aux_mem_lem_2691 aux_sym_8599)).2.2.2.2.2.1 y ((ce D c aux_sym_8599).1.ge hy)
    have cl := mem_closure_image (f := fun g : aux_sym_5046 D.n ℝ => g *ᵥ c) (continuous_id.matrix_mulVec continuous_const).continuousAt
      ((el D).2.2.2.1 c aux_sym_8599 Y ((ce D c aux_sym_8599).2.1.le hY))
    rw [← aux_sym_5223] at cl
    choose Z aux_sym_5944 using fun i : Fin (K.N + 1) => aux_sym_10258.ex μ (aux_mem_lem_2616 o (m.aux_sym_7014 (I (i.cast (congrArg (· + 1) h)))))
    obtain ⟨W, aux_sym_3055, aux_sym_2416⟩ := aux_mem_lem_1954 aux_sym_5355 fun i => ⟨_, aux_mem_lem_2616 o (m.aux_sym_7014 _), aux_sym_5944 i⟩
    have hG := (aux_sym_10006 D).sub_mem (aux_mem_lem_2616 o aux_sym_10016) ((aux_sym_10006 D).mul_mem ((aux_sym_10006 D).algebraMap_mem (μ.val c l)) ((aux_sym_10006 D).pow_mem
      (aux_sym_298.MatrixDetNs28.aux_sym_9876 aux_sym_3055 fun y hy => (aux_sym_10258.aux_decl_357 aux_sym_5944 y hy).2.symm.trans (aux_sym_2416 y hy).2) T.k))
    refine sub_eq_zero.1 (isClosed_singleton.closure_subset_iff.2 ?_
      (((aux_sym_10665.P.continuous_lem_21 K.toAuxStruct68 hG.1 y hy).mono ?_).mem_closure_image cl))
    · rintro _ ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      exact sub_eq_zero.2 (aux_sym_8060 g hg)
    · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact hg.1.2.2.2 c aux_sym_8599
  refine ⟨μ.val c l, fun z => ?_, main⟩
  obtain ⟨I, p, -⟩ := m.aux_sym_8220 (o.sec c)
  exact p (by rw [map_mul, show T.ev (o.sec c) (m.J I) = 0 from (main I c aux_sym_8599).trans (by rw [z, zero_mul]), mul_zero])
end aux_sym_4729.C.AuxNs6089
