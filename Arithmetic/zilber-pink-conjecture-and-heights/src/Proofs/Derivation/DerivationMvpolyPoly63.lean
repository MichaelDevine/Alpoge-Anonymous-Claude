import Proofs.Derivation.DerivationMvpolyMatrixDefs3
import Proofs.NumberField.NumberFieldMvpolyMatrix126
import Proofs.MvPolynomial.MvpolyPolyMatrixMem9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961.P
open Matrix Finset Complex Filter Topology aux_sym_6671.L
open aux_sym_2962 (AuxStruct76)
open AuxNs6498 (aux_decl_38 AuxNs38)
open aux_sym_4702 (aux_sym_4014 aux_sym_6157 AuxNs895)
open aux_sym_4729.C.AuxNs5729 (AuxNs862)
section
variable {B B' : Type} [CommRing B] [CommRing B'] {N n R j : ℕ} {P : aux_sym_6279 B N n}
theorem of_sum_lem_26 {S : ℕ → B → Prop} (k : AuxNs862 R S) (aux_sym_10678 : N ≤ R) (n1 : n ≤ R) (ok : P.AuxNs149) (aux_sym_8177 : ∀ i l a, j ≤ l → S l a → S (l + 3) (P.d i a))
    (aux_sym_7230 : ∀ u a, u.length ≤ 3 → ∀ q, S j (P.aux_sym_3864 u a q))
    (bs : ∀ b p q, (P.l b ᵥ* P.c p) q = ∑ i, (P.l i q * P.aux_sym_3864 [i] b p - P.l i p * P.aux_sym_3864 [i] b q))
    (h : ∀ i, ∃ w b, w.length ≤ 2 ∧ P.aux_sym_3864 w b = Pi.single i 1) : (∀ i p q, S j (P.Γ i p q)) ∧ ∀ p i q, S (j + 12) (P.c p i q) := by
  replace aux_sym_10678 := (Fintype.card_fin N).trans_le aux_sym_10678
  have e : ∀ i u a, P.aux_sym_3864 (i :: u) a = P.d i ∘ P.aux_sym_3864 u a + P.aux_sym_3864 u a ᵥ* P.Γ i := fun _ _ _ => rfl
  have g : ∀ i p q, S j (P.Γ i p q) := fun i p q => by
    obtain ⟨w, b, l, s⟩ := h p
    simpa [e, s, Pi.single_apply, apply_ite (P.d i)] using aux_sym_7230 (i :: w) b (Nat.succ_le_succ l) q
  have x : ∀ a u p q, S (j + 4 * u.length + 4) ((P.aux_sym_3864 u a ᵥ* P.c p) q) := fun a u => by
    induction u with
    | nil => exact fun p q => (congrArg (S _) (bs a p q)).mpr (k.aux_sym_5526 ((Fintype.card_fin n).trans_le n1) fun i =>
        k.aux_sym_60 (k.mul (aux_sym_7230 [] i (by simp) q) (aux_sym_7230 _ _ (by simp) p)) (k.mul (aux_sym_7230 [] i (by simp) p) (aux_sym_7230 _ _ (by simp) q)))
    | cons i u ih =>
      intro p q
      have : (P.aux_sym_3864 (i :: u) a ᵥ* P.c p) q = P.d i ((P.aux_sym_3864 u a ᵥ* P.c p) q) + (∑ l, (P.aux_sym_3864 u a ᵥ* P.c p) l * P.Γ i l q +
          ∑ l, P.Γ i l p * (P.aux_sym_3864 u a ᵥ* P.c l) q) := by
        rw [e, add_vecMul, vecMul_vecMul, eq_add_of_sub_eq (ok.aux_sym_1508 i p), vecMul_add, vecMul_add, ← vecMul_vecMul, aux_decl_296, vecMul_sum]
        simp only [vecMul_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, transpose_apply, smul_eq_mul]
        simp only [vecMul, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib, map_apply, Function.comp_apply,
          mul_comm (P.c p _ q)]
        ring
      rw [this]
      exact k.add (aux_sym_8177 i _ _ (by omega) (ih p q)) (k.add (k.aux_decl_262 aux_sym_10678 (ih p) fun l => k.le (g i l q)) (k.aux_decl_262 aux_sym_10678 (fun l => k.le (g i l p)) fun l => ih l q))
  refine ⟨g, fun p i q => ?_⟩
  obtain ⟨w, b, l, s⟩ := h i
  simpa [s] using k.le (x b w p q) (j := j + 12)
theorem exists_of_ring_hom_coeff_lem (ok : P.AuxNs149) (𝒬) {φ : B' →+* B} (inj : Function.Injective φ) (a : ∀ b, P.t b ∈ φ.range ∧ ∀ i, P.l b i ∈ φ.range ∧
    ∀ j, P.Γ b i j ∈ φ.range) (a' : ∀ i, P.h i ∈ φ.range ∧ ∀ j k, P.c i j k ∈ φ.range) (q : ∀ Q ∈ 𝒬, ∀ e, (P.τ Q).coeff e ∈ φ.range)
    (st : ∀ i a, P.d i (φ a) ∈ φ.range) (g : ∀ i, ∃ w b, P.aux_sym_3864 w b = Pi.single i 1) : ∃ P' : aux_sym_6279 B' N n, P'.AuxNs149 ∧ P'.aux_sym_10408 φ 𝒬 P := by
  choose t ht using fun i => (a i).1
  choose c hc using fun i j k => (a' i).2 j k
  choose h hh using fun i => (a' i).1
  choose Γ hΓ using fun i j k => ((a i).2 j).2 k
  choose l hl using fun i j => ((a i).2 j).1
  choose! τ hτ using fun Q (u : Q ∈ 𝒬) => (MvPolynomial.mem_range_map_iff_coeffs_subset (f := φ) (x := P.τ Q)).2 fun b p =>
    let ⟨e, _, v⟩ := MvPolynomial.mem_coeffs_iff.1 p; v ▸ q Q u e
  choose d hd using st
  let P' : aux_sym_6279 B' N n := ⟨t, fun i => .mk' (AddMonoidHom.mk' (d i) fun a b => inj (by simp only [hd, map_add])).toIntLinearMap
    fun a b => inj (by simp [hd]), fun i => of (c i), h, fun i => of (Γ i), of l, τ⟩
  have up : P'.aux_sym_10408 φ 𝒬 P := ⟨(funext hh).symm, (Matrix.ext hl).symm, fun i => (Matrix.ext (hc i)).symm,
    fun Q a => (hτ Q a).symm, fun i => ⟨(ht i).symm, (Matrix.ext (hΓ i)).symm, fun a => (hd i a).symm⟩⟩
  refine ⟨P', of_submodule_lem_16 up inj ok fun i => ?_, up⟩
  obtain ⟨w, b, s⟩ := g i
  exact Submodule.subset_span ⟨w, b, funext fun k => inj (Eq.trans (by simp [Pi.single_apply, apply_ite φ])
    (congrFun ((eq_of_list_lem_8 up w b).trans s) k).symm)⟩
end
variable {D : AuxStruct54} {K : AuxStruct76 D} {μ : aux_sym_601 K} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {ψ : T.F →+* μ.M} {x : T.X}
theorem aux_lem_18508 (el : aux_sym_2902.auxDef_7869) (aux_sym_4826 : AuxNs2474) (fs : auxDef_1194) (va : auxDef_663) (pt : auxDef_2992) (fr : auxDef_9268) (hk : algHomSubringComplexDef) (aux_sym_3262 : aux_decl_878 μ o m ψ) {s : AuxNs38} {l : ℕ}
    {H : aux_sym_7836.AuxNs4060 s.N l} {ν 𝒬 E₀} (sh : AuxStruct242 s H ν 𝒬) (aux_sym_3597 : aux_sym_5171 D s E₀) {a : AuxStruct8 m s.m} {P : aux_sym_6279 a.A s.N s.m} {c : AuxNs165 μ s.m} {𝓔}
    (dt : AuxStruct249 o ψ a P c 𝓔) (aux_sym_8983 : AuxNs2181 P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀) (aux_sym_8594 : T.ev x a.u ≠ 0)
    (W : ∀ a : AuxStruct8 m s.m, aux_sym_6279 a.A s.N s.m → Prop) (hW : W a P) :
    ∃ b : AuxStruct28 o m H 𝒬 E₀, AuxStruct249 o ψ b.toAuxStruct8 b.P c 𝓔 ∧ (b.E = fun y => 𝓔.map (μ.val y)) ∧ W b.toAuxStruct8 b.P := by
  classical
  obtain ⟨aux_sym_8806, ex, al⟩ := (pt T m s.m).1 a
  have ok := dt.ok
  have aux_sym_5923 := dt.aux_sym_5923
  have f := fun x ε (h : a.aux_sym_6738 x ε) => fr D s l H ν 𝒬 E₀ sh aux_sym_3597 K μ c a.A P _ 𝓔 _ ε ok dt.re (aux_sym_5923 x (aux_lem_25286 a h.1)) (aux_lem_13484 aux_sym_3262 h)
  have iso : ∀ x ε, a.aux_sym_6738 x ε → ∃ g, AuxNs199 P 𝒬 ε g := fun x ε h =>
    let ⟨_, ⟨g, k, p, gi, e⟩, q⟩ := f x ε h; ⟨g, ((q g gi).2 aux_sym_8983).2 ⟨k, p, e⟩⟩
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  have : CharZero a.A := (ψ.comp a.A.subtype).charZero
  refine ⟨⟨a, P, ⟨ok, dt.aux_sym_10975, fs s l H ν 𝒬 a.A P sh ok fun ε => ?_⟩, fun y => 𝓔.map (μ.val y), fun x ε h => ⟨iso x ε h,
    fun g gi => ((f x ε h).2.2 g gi).imp_right fun q => (q aux_sym_8983).1, fun γ p => ?_, fun aux_sym_4870 z hd => ?_⟩, fun x w u aux_sym_7481 aux_sym_6643 => ?_⟩,
    dt, rfl, hW⟩
  · obtain ⟨σ, x, h⟩ := al (fun z => aux_sym_8594 (by rw [z, map_zero])) ε
    obtain ⟨g, g1, g2⟩ := iso x _ h
    have e : σ.symm.toRingHom.comp (σ.toRingHom.comp ε) = ε := RingHom.ext fun _ => σ.symm_apply_apply _
    exact ⟨_, e ▸ aux_lem_29650 g1 σ.symm.toRingHom, fun Q q => by
      rw [RingHom.ext_int (Int.castRingHom ℂ) (σ.symm.toRingHom.comp (Int.castRingHom ℂ)), ← mvpoly_eq_of_matrix_ring_hom_lem_2, g2 Q q,
        MvPolynomial.map_map, e]⟩
  · obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨e, e1, e2⟩ := aux_sym_6142 aux_sym_4826 va pt hk aux_sym_3262 dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (aux_mem_lem_910 a γ p ▸ (T.aux_sym_2867 γ a.u x).trans_ne h.1)
    rw [show π.comp a.A.subtype = a.A.subtype from RingHom.ext fun f => aux_sym_10978 q p (h.2 f)] at e1
    have j : ∀ i b, a.d i (a.A.subtype (P.t b)) = if i = b then 1 else 0 := fun i b =>
      (congrArg _ (dt.aux_sym_10975 b).1).trans ((a.ht b).2 i)
    have j' : (of fun b i => a.d i (a.A.subtype (P.t b))) = 1 := Matrix.ext fun b i =>
      (j i b).trans (by rw [one_apply]; exact if_congr eq_comm rfl rfl)
    obtain rfl := (aux_sym_4826 _ _ _ _ _ P P _ _ _ e 1 ok ok e1 (by rw [j', mul_one])).1 1 ⟨e1.ext, ⟨isUnit_one, fun x => by simp⟩, by simp,
      fun i => by
        rw [show (1 : aux_sym_5046 s.N T.F).map (a.d i) = 0 from Matrix.ext fun p q => by simp [one_apply, apply_ite (a.d i)], zero_add,
          one_mul, mul_one, aux_sym_6279.aux_sym_281]
        simp only [j, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true],
      by rw [j', Matrix.mul_one, Matrix.one_mul]⟩
    rw [t, show e₀ = 1 from Matrix.ext fun i j => ((aux_sym_3262.val _ _ _).1 (v i j)).2.symm.trans ((congrArg (fun M => μ.val _ (M i j))
      (Matrix.map_one ψ (map_zero _) (map_one _))).trans (AuxNs3395.aux_sym_62 (aux_mem_lem_2199 o x) i j).2), Matrix.one_mul]
  · obtain ⟨α, Q, a1, a2, -, a3⟩ := el D _ (aux_mem_lem_2199 o x) z hd
    obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (aux_lem_12350 a1)
    have e := (o.eqv γ x).trans a2
    obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 e.symm
    obtain ⟨_, -, e2⟩ := aux_sym_6142 aux_sym_4826 va pt hk aux_sym_3262 dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) h.1))
    obtain ⟨g, gi, -⟩ := iso x ε h
    obtain ⟨rk, lm, -⟩ := ((f x ε h).2.2 g gi).1
    obtain ⟨Y, hY⟩ := matrix_eq_lem_2 rk
    rw [e] at t
    beta_reduce
    generalize 𝓔.map (μ.val (o.pr x)) = V at t lm hY
    have aux_sym_9569 : ∀ Q : Polynomial ℚ, V * aux_decl_38 (Polynomial.aeval (o.mat γ) Q) = Polynomial.aeval e₀ Q * V := fun Q => by
      rw [show aux_decl_38 _ = _ from (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix (o.mat γ) Q).symm]
      induction Q using Polynomial.induction_on with
      | C r => simp [Algebra.algebraMap_eq_smul_one]
      | add p q a b => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, a, b]
      | monomial k r a =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X, ← Matrix.mul_assoc, a,
          Matrix.mul_assoc, Matrix.mul_assoc]
        exact congrArg _ t
    refine aux_sym_5093 (sh.aux_sym_8325.1 ▸ sh.aux_sym_8325.2.1.aux_sym_9261) gi (fun f => aux_sym_4870 _ _ (aux_lem_360 (h.2 f))) (fun i j => aux_sym_4870 _ _ (v i j)) Q
      (gi.1.mul_left_cancel (aux_decl_336 (E := V) (X := Y * g) (gi.1.mul_left_cancel (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hY, one_mul, mul_one])) ?_))
    rw [gi.2.1, mulVec_mulVec, Matrix.mul_assoc, ← lm, Matrix.mul_assoc, Matrix.mul_assoc, ← aux_sym_9569, ← a3]
    exact congrArg (fun M : aux_sym_5046 D.n ℂ => g * (V * M)) (aux_eq_lem_10227 (Rat.castHom ℂ) z).symm
  · have aux_sym_8248 : Tendsto w (𝓝 0) (𝓝[D.X] o.pr x) := let ⟨d, e⟩ := complex_deriv_eq_of_dist_lem_2 K aux_sym_7481 (Metric.mem_ball_self one_pos)
      aux_sym_6643 ▸ ((aux_sym_2962.Ab.tendsto_nhds_lem_177 K.toAuxStruct68 (aux_sym_7481.2.1 0 (Metric.mem_ball_self one_pos))).comp d.continuousAt).congr' (e.mono fun _ => Eq.symm)
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 (o.sc _ (aux_mem_lem_2199 o x)).1.symm
    have : Nonempty (a.A →+* ℂ) := (ex x u).nonempty
    choose! ε hε using ex
    have nb := (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self one_pos)).and (((continuous_lem_157 K o a.hu.1 _
      (aux_mem_lem_2199 o x)).tendsto.comp aux_sym_8248).eventually_ne (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) u)))
    refine ⟨fun z => ε (o.sec (w z)), nb.eventually_nhds.mono fun z p => ?_⟩
    obtain ⟨p1, p2⟩ := p.self_of_nhds
    have h := hε _ p2
    have e := (o.sc _ (aux_sym_7481.2.1 z p1)).1
    have r := e ▸ aux_sym_5923 _ (aux_lem_25286 a p2)
    have v := e ▸ aux_lem_13484 aux_sym_3262 h
    have h_step_43641 := e ▸ (f _ _ h).1
    have q : ∀ b : a.A, (fun z => ε (o.sec (w z)) b) =ᶠ[𝓝 z] fun z => μ.val (w z) (ψ b) := fun b => p.mono fun z p =>
      (aux_lem_13484 aux_sym_3262 (hε _ p.2) b).2.symm.trans (congrArg (μ.val · _) (o.sc _ (aux_sym_7481.2.1 z p.1)).1)
    have q' := fun j => (q (P.t j)).deriv_eq.trans (congrArg (fun t => deriv (fun z => μ.val (w z) t) z) (dt.re.co j).1)
    simp only [q']
    refine ⟨h, fun b => ((deriv_sum_of_complex_lem_8 aux_sym_7481 p1 r (v b).1).congr_of_eventuallyEq (q b)).congr_deriv (sum_congr rfl fun j _ => congrArg _
      ((congrArg _ ((dt.re.co j).2.1 b)).symm.trans (v _).2)), fun i k => (deriv_sum_of_complex_lem_8 aux_sym_7481 p1 r (h_step_43641 i k)).congr_deriv ?_⟩
    rw [Matrix.sum_mul, Matrix.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul]
    exact congrArg _ ((congrArg (fun M => μ.val _ (M i k)) (dt.re.co j).2.2.2).trans
      (AuxNs3395.mul r.1 (fun _ _ => v _) (fun i k => ⟨h_step_43641 i k, rfl⟩) i k).2)

end aux_sym_6671.aux_sym_7961.P
